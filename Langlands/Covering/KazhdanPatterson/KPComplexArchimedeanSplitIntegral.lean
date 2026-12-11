import Langlands.Covering.KazhdanPatterson.KPComplexLiftHeight
import Langlands.Covering.KazhdanPatterson.KPComplexJacquetCrossRatio
import Langlands.Covering.KazhdanPatterson.KPSelectedPlaceProductHaar
import Langlands.Covering.KazhdanPatterson.KPThetaWhittakerPlaceSplittingProof
import Langlands.Covering.KazhdanPatterson.KPComplexJacquetContinuationConstruction
import Langlands.Covering.KazhdanPatterson.KPComplexJacquetFunctionalEquationReduction
import Langlands.Covering.BorelBruhatCosets
import Langlands.Global.Factors.CuspidalPairEisensteinUnfoldingCells
import Langlands.Global.RankinSelberg.RectangleTateMeasure
import Langlands.Global.AdelicCoordinateExhaustion
import Langlands.Global.AdelicCoordinateInclusions

/-!
# The complex factor of the Jacquet integral as a product of local integrals

Over a totally complex number field `K`, the complex factor of the Jacquet integrand of a section
with complex components `F_v(s_v)` (flat families) is integrated against the indicator of the
families of adeles that are integral at every finite place. The result is
`c_K^{-|N|} ∏_v J_v(F_v(s_v + ν))`, where `J_v` is the Kazhdan–Patterson Jacquet integral of
`GL_r(ℂ)` in the coordinates of `N`, `|N| = r(r - 1)/2` is the number of coordinates, and
`c_K` is the covolume of the selected-place lattice (`kpSelectedPlaceCovolume`).
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory ComplexConjugate
open NumberField Langlands.Global Langlands.GeneralLinear Langlands.Covering.GenuineAutomorphic
open Langlands.Global.AdelicCoordinateExhaustion
open Langlands.LocalFactor.Archimedean (complexStandardMeasure complexStandardCharacter)
open PrimitiveAdelicHeight
open NormalizedTwoCocycle.Extension (inl projection)

attribute [local instance] trivialCoefficientAction

universe u w

section Transpose

variable {a b β : Type*} [Fintype a] [Fintype b] [MeasurableSpace β]

/-- **Fubini over the second index.** For a doubly indexed product measure, the integral of a
product over the second index of functions of the corresponding columns is the product of the
integrals. -/
theorem integral_pi_pi_prod_column (m : Measure β) [SigmaFinite m] (g : b → (a → β) → ℂ) :
    ∫ y : a → b → β, ∏ j, g j (fun i => y i j) ∂(Measure.pi fun _ => Measure.pi fun _ => m) =
      ∏ j, ∫ z : a → β, g j z ∂(Measure.pi fun _ => m) := by
  let e : (a → b → β) ≃ᵐ (b → a → β) :=
    ((MeasurableEquiv.curry a b β).symm.trans
      (MeasurableEquiv.piCongrLeft (fun _ => β) (Equiv.prodComm a b))).trans
      (MeasurableEquiv.curry b a β)
  have h1 := Langlands.Global.RankinSelbergGlobal.RectangleTate.measurePreserving_uncurry
    (a := a) (b := b) (β := β) (fun _ _ => m)
  have h2 := measurePreserving_piCongrLeft (fun _ : b × a => m) (Equiv.prodComm a b)
  have h3 := (Langlands.Global.RankinSelbergGlobal.RectangleTate.measurePreserving_uncurry
    (a := b) (b := a) (β := β) (fun _ _ => m)).symm
  have he : MeasurePreserving e (Measure.pi fun _ => Measure.pi fun _ => m)
      (Measure.pi fun _ => Measure.pi fun _ => m) := h3.comp (h2.comp h1)
  have hy : ∀ (y : a → b → β) (j : b), e y j = fun i => y i j := by
    intro y j
    funext i
    change Equiv.piCongrLeft (fun _ => β) (Equiv.prodComm a b) (Function.uncurry y)
      ((Equiv.prodComm a b) (i, j)) = y i j
    rw [Equiv.piCongrLeft_apply_apply]
    rfl
  calc ∫ y : a → b → β, ∏ j, g j (fun i => y i j) ∂(Measure.pi fun _ => Measure.pi fun _ => m)
      = ∫ y : a → b → β, ∏ j, g j (e y j) ∂(Measure.pi fun _ => Measure.pi fun _ => m) := by
        simp_rw [hy]
    _ = ∫ z : b → a → β, ∏ j, g j (z j) ∂(Measure.pi fun _ => Measure.pi fun _ => m) :=
        he.integral_comp' (fun z : b → a → β => ∏ j, g j (z j))
    _ = ∏ j, ∫ z : a → β, g j z ∂(Measure.pi fun _ => m) := integral_fintype_prod_eq_prod _

end Transpose

section Coordinates

variable {r : ℕ} {R : Type*} [AddCommMonoid R]

/-- The coordinates `permutationInversions r w₀⁻¹` of the Jacquet integral are the inversion roots
of the longest permutation `w₀ = Fin.revPerm`. -/
def kpRevInversionRootEquiv (r : ℕ) :
    InversionRoot (Fin.revPerm : Equiv.Perm (Fin r)) ≃
      ↥(permutationInversions r (Fin.revPerm : Equiv.Perm (Fin r))⁻¹) :=
  Equiv.subtypeEquivRight fun ij => by simp [IsInversionRoot, permutationInversions]

/-- The sum of the entries just above the diagonal of a Weyl inversion matrix is the sum of its
coordinates at the adjacent positions. -/
theorem simpleRootEntrySum_weylInversionMatrix_eq_sum (w : Equiv.Perm (Fin r))
    (X : permutationInversions r w⁻¹ → R) :
    simpleRootEntrySum (weylInversionMatrix w X) =
      ∑ q : ↥(permutationInversions r w⁻¹), if (q.1.2 : ℕ) = q.1.1 + 1 then X q else 0 := by
  classical
  let H : Fin r × Fin r → R := fun x =>
    if h : x ∈ permutationInversions r w⁻¹ then (if (x.2 : ℕ) = x.1 + 1 then X ⟨x, h⟩ else 0)
    else 0
  have hR : (∑ q : ↥(permutationInversions r w⁻¹),
      if (q.1.2 : ℕ) = q.1.1 + 1 then X q else 0) = ∑ x, H x := by
    rw [← Finset.sum_subset (Finset.subset_univ (permutationInversions r w⁻¹))
      (fun x _ hx => by simp only [H, hx, dite_false]),
      ← Finset.sum_coe_sort (permutationInversions r w⁻¹) H]
    refine Finset.sum_congr rfl fun q _ => ?_
    simp only [H, q.2, dite_true]
  rw [hR, simpleRootEntrySum, ← Finset.univ_product_univ, Finset.sum_product]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  simp only [H, weylInversionMatrix, Matrix.of_apply]
  split_ifs <;> rfl

/-- The same sum, indexed by the inversion roots of the longest permutation. -/
theorem simpleRootEntrySum_weylInversionMatrix_eq_sum_inversionRoot
    (X : permutationInversions r (Fin.revPerm : Equiv.Perm (Fin r))⁻¹ → R) :
    simpleRootEntrySum (weylInversionMatrix Fin.revPerm X) =
      ∑ p : InversionRoot (Fin.revPerm : Equiv.Perm (Fin r)),
        if (p.1.2 : ℕ) = p.1.1 + 1 then X (kpRevInversionRootEquiv r p) else 0 := by
  rw [simpleRootEntrySum_weylInversionMatrix_eq_sum]
  exact (Equiv.sum_comp (kpRevInversionRootEquiv r)
    (fun q => if (q.1.2 : ℕ) = q.1.1 + 1 then X q else 0)).symm

end Coordinates

section Character

variable {K : Type u} [Field K] [NumberField K] [IsTotallyComplex K] {r : ℕ}

local notation "S∞" => kpArchimedeanPlaces K
local notation "W" => permutationInversions r (Fin.revPerm : Equiv.Perm (Fin r))⁻¹

theorem addChar_map_finset_sum {ι A M : Type*} [AddCommMonoid A] [CommMonoid M]
    (ψ : AddChar A M) (s : Finset ι) (f : ι → A) :
    ψ (∑ i ∈ s, f i) = ∏ i ∈ s, ψ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, AddChar.map_add_eq_mul, ih]

/-- The complex coordinates at a complex place `v` of a family of adeles indexed by the
coordinates of the Jacquet integral, reindexed by the inversion roots of `w₀`. -/
def kpComplexInversionCoordinates (Y : W → Adeles K) (v : NumberField.InfinitePlace K) :
    InversionRoot (Fin.revPerm : Equiv.Perm (Fin r)) → ℂ :=
  fun q => InfinitePlace.Completion.ringEquivComplexOfIsComplex (IsTotallyComplex.isComplex v)
    ((Y (kpRevInversionRootEquiv r q)).1 v)

omit [IsTotallyComplex K] in
/-- Multiplying by the idempotent of the archimedean places keeps the archimedean components of
an adele and kills the finite ones. -/
theorem kpPlaceSetIdempotent_archimedean_mul (a : Adeles K) :
    kpPlaceSetIdempotent S∞ * a =
      ∑ v, HeckeFunctionalEquation.infiniteAdditiveInclusion K v (a.1 v) := by
  classical
  rw [kpPlaceSetIdempotent_archimedeanPlaces]
  refine Prod.ext ?_ ?_
  · rw [Prod.fst_mul, Prod.fst_sum, one_mul]
    simp only [HeckeFunctionalEquation.infiniteAdditiveInclusion]
    exact (Finset.univ_sum_single a.1).symm
  · rw [Prod.snd_mul, Prod.snd_sum, zero_mul]
    exact (Finset.sum_eq_zero fun _ _ => rfl).symm

/-- **The character at the archimedean coordinates.** If `ψ` restricts at every complex place
to the standard character of `ℂ`, then `ψ̄` of the sum of the simple-root entries of the Weyl
inversion matrix of `1_∞ · Y` is the product over the complex places of the conjugate standard
character of the corresponding sums of the complex coordinates. -/
theorem kpArchimedeanCharacter_eq_prod (ψ : AddChar (Adeles K) Circle)
    (hψ : ∀ (v : NumberField.InfinitePlace K) (x : InfiniteCompletion K v),
      ψ (HeckeFunctionalEquation.infiniteAdditiveInclusion K v x) =
        complexStandardCharacter (InfinitePlace.Completion.ringEquivComplexOfIsComplex
          (IsTotallyComplex.isComplex v) x))
    (Y : W → Adeles K) :
    ((ψ (-simpleRootEntrySum (weylInversionMatrix Fin.revPerm
        (kpPlaceSetIdempotent S∞ • Y))) : Circle) : ℂ) =
      ∏ v, conj ((complexStandardCharacter
        (∑ q : InversionRoot (Fin.revPerm : Equiv.Perm (Fin r)),
          if (q.1.2 : ℕ) = q.1.1 + 1 then kpComplexInversionCoordinates Y v q else 0) :
            Circle) : ℂ) := by
  classical
  have hsum : simpleRootEntrySum (weylInversionMatrix Fin.revPerm
      (kpPlaceSetIdempotent S∞ • Y)) =
      ∑ v, HeckeFunctionalEquation.infiniteAdditiveInclusion K v
        (∑ q : InversionRoot (Fin.revPerm : Equiv.Perm (Fin r)),
          if (q.1.2 : ℕ) = q.1.1 + 1 then (Y (kpRevInversionRootEquiv r q)).1 v else 0) := by
    rw [simpleRootEntrySum_weylInversionMatrix_eq_sum_inversionRoot]
    simp_rw [map_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    split_ifs
    · rw [Pi.smul_apply, smul_eq_mul, kpPlaceSetIdempotent_archimedean_mul]
    · simp
  have hprod : ∀ f : NumberField.InfinitePlace K → Circle,
      ((∏ v, f v : Circle) : ℂ) = ∏ v, (f v : ℂ) := fun f => map_prod Circle.coeHom f _
  rw [hsum, AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj, addChar_map_finset_sum, hprod,
    map_prod (starRingEnd ℂ)]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [hψ, map_sum]
  congr 3
  refine Finset.sum_congr rfl fun q _ => ?_
  split_ifs
  · rfl
  · exact map_zero _

end Character

section Pointwise

variable {K : Type u} [Field K] [NumberField K] [IsTotallyComplex K] {n : ℕ} [NeZero n] {r : ℕ}
  {A : Type w} [CommGroup A]
  {D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A}

local notation "S∞" => kpArchimedeanPlaces K
local notation "W" => permutationInversions r (Fin.revPerm : Equiv.Perm (Fin r))⁻¹
local notation "Place" => NumberField.InfinitePlace K

/-- A family whose image is `σ(w₀)⁻¹` has complex coordinates `w₀⁻¹` at every complex place. -/
theorem kpComplexCoordinates_eq_permutation_inv
    (σ : RationalGL K r →* D.cocycle.Extension)
    (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)
    {xb : D.RestrictedLocalCovers}
    (hxb : D.coverMap xb = (σ (GroupScheme.GeneralLinear.permGL K Fin.revPerm))⁻¹) (v : Place) :
    kpComplexCoordinates D xb v = (permutation r ℂ Fin.revPerm)⁻¹ := by
  have h := kpAdelicGLEval_projection_coverMap (D := D) xb (.inr v)
  rw [hxb, map_inv, hσ, permGL_eq_permutation, CuspidalPairEisenstein.rational_permutation,
    map_inv] at h
  unfold kpComplexCoordinates
  rw [show projection (D.localCocycle (.inr v)) (xb (.inr v)) = (xb (.inr v)).right from rfl,
    ← h, map_inv]
  congr 1
  apply Units.ext
  ext i k
  change InfinitePlace.Completion.ringEquivComplexOfIsComplex (IsTotallyComplex.isComplex v)
      (kpAdeleEval (.inr v) ((permutation r (Adeles K) Fin.revPerm : Matrix _ _ _) i k)) =
    (permutation r ℂ Fin.revPerm : Matrix _ _ _) i k
  rw [permutation_entry, permutation_entry]
  split_ifs <;> simp <;> first | exact map_one _ | exact map_zero _

/-- The complex unipotent element at `v` attached to coordinates `Y` is the element of
`N(ℂ)` with the inversion coordinates `kpComplexInversionCoordinates Y v`. -/
theorem kpComplexWeylUnipotent_eq_inversionCoordinates (Y : W → Adeles K) (v : Place) :
    kpComplexWeylUnipotent Y v =
      ((inversionCoordinates (F := ℂ) Fin.revPerm).symm
        (kpComplexInversionCoordinates Y v)).val := by
  classical
  set u := kpUpperUnipotentEval (.inr v)
    (borelMatrixUpperUnipotent (weylInversionMatrix Fin.revPerm Y)) with hu_def
  have hu := u.2
  rw [mem_upperUnipotent_iff] at hu
  apply Units.ext
  ext i k
  rw [inversionCoordinates_symm_entry]
  change InfinitePlace.Completion.ringEquivComplexOfIsComplex (IsTotallyComplex.isComplex v) (u.val.val i k) = _
  rcases lt_trichotomy i k with hik | rfl | hik
  · have hinv : IsInversionRoot (Fin.revPerm : Equiv.Perm (Fin r)) (i, k) := by
      simp [IsInversionRoot, hik]
    have hmem : (i, k) ∈ permutationInversions r (Fin.revPerm : Equiv.Perm (Fin r))⁻¹ := by
      simpa [IsInversionRoot, permutationInversions] using hinv
    rw [dite_eq_left_of_eq_true (eq_true hinv), hu_def,
      kpUpperUnipotentEval_borelMatrixUpperUnipotent_apply _ _ hik]
    simp only [weylInversionMatrix, Matrix.of_apply, hmem, dite_true]
    rfl
  · rw [dite_eq_right_of_eq_false (eq_false fun h => lt_irrefl _ h.1),
      ite_eq_left_of_eq_true _ _ (eq_true rfl), hu.2]
    exact map_one _
  · rw [dite_eq_right_of_eq_false (eq_false fun h => lt_asymm h.1 hik),
      ite_eq_right_of_eq_false _ _ (eq_false hik.ne'), hu.1 _ _ hik]
    exact map_zero _

/-- **The complex factor at the archimedean coordinates.** For flat families `F_v` and a family
`xb` whose image is `σ(w₀)⁻¹`, the complex factor of the Jacquet integrand at `1_∞ · Y` is the
product over the complex places of the local Jacquet integrands of `F_v(s_v + ν)` at the complex
coordinates of `Y`. -/
theorem kpArchimedeanJacquetFactor_smul_eq_prod {j : KPComplexPlaceLiftFamily D}
    (hsec : ∀ v g, kpComplexPlaceLinearEquiv (IsTotallyComplex.isComplex v) r
      (projection (D.localCocycle (.inr v)) (j v g)) = g)
    (σ : RationalGL K r →* D.cocycle.Extension)
    (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)
    {xb : D.RestrictedLocalCovers}
    (hxb : D.coverMap xb = (σ (GroupScheme.GeneralLinear.permGL K Fin.revPerm))⁻¹)
    {k : Place → Fin r → ℤ} {Fl : Place → (Fin r → ℂ) → GeneralLinear r ℂ → ℂ}
    (hF : ∀ v, IsKPComplexFlatFamily (k v) (Fl v)) (s : Place → Fin r → ℂ) (ν : Fin r → ℂ)
    (ψ : AddChar (Adeles K) Circle)
    (hψ : ∀ (v : Place) (x : InfiniteCompletion K v),
      ψ (HeckeFunctionalEquation.infiniteAdditiveInclusion K v x) =
        complexStandardCharacter (InfinitePlace.Completion.ringEquivComplexOfIsComplex
          (IsTotallyComplex.isComplex v) x))
    (Y : W → Adeles K) :
    kpArchimedeanJacquetFactor j xb (fun v => Fl v (s v)) ν ψ (kpPlaceSetIdempotent S∞ • Y) =
      ∏ v, kpComplexCoordinateJacquetIntegrand (Fl v (s v + ν))
        (kpComplexInversionCoordinates Y v) := by
  set x : Place → GeneralLinear r ℂ := fun v => (permutation r ℂ Fin.revPerm)⁻¹ *
    ((inversionCoordinates (F := ℂ) Fin.revPerm).symm (kpComplexInversionCoordinates Y v)).val
    with hx
  have h1 : ∀ v, kpComplexCoordinates D xb v *
      kpComplexWeylUnipotent (kpPlaceSetIdempotent S∞ • Y) v = x v := fun v => by
    rw [kpComplexWeylUnipotent_smul, kpComplexCoordinates_eq_permutation_inv σ hσ hxb,
      kpComplexWeylUnipotent_eq_inversionCoordinates]
  have h1' : (fun v => kpComplexCoordinates D xb v *
      kpComplexWeylUnipotent (kpPlaceSetIdempotent S∞ • Y) v) = x := funext h1
  have hprod : ∏ v, Fl v (s v) (kpComplexCoordinates D xb v *
      kpComplexWeylUnipotent (kpPlaceSetIdempotent S∞ • Y) v) = ∏ v, Fl v (s v) (x v) :=
    Finset.prod_congr rfl fun v _ => by rw [h1 v]
  rw [kpArchimedeanJacquetFactor, hprod, h1', kpArchimedeanCharacter_eq_prod ψ hψ Y,
    mul_comm (∏ v, Fl v (s v) (x v)), borelIwasawaHeightCharacter_mul_prod_flat hsec hF s ν x,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [kpComplexCoordinateJacquetIntegrand, mul_comm]

end Pointwise

section Integral

open Langlands.Global.RankinSelbergGlobal.RectangleTate

attribute [local instance] completionMeasurableSpace completionBorelSpace completionSecondCountable
  completionLocallyCompact

theorem continuous_kpComplexCoordinateJacquetIntegrand {r : ℕ}
    {f : GeneralLinear r ℂ → ℂ} (hf : Continuous f) :
    Continuous (kpComplexCoordinateJacquetIntegrand f) := by
  unfold kpComplexCoordinateJacquetIntegrand
  exact continuous_kpComplexJacquetCharacter.mul (hf.comp (continuous_const.mul
    (continuous_subtype_val.comp (inversionCoordinates (F := ℂ) Fin.revPerm).symm.continuous)))

/-- The local Jacquet integrand in the coordinates indexed by `permutationInversions r w₀⁻¹`
is measurable. -/
theorem measurable_kpComplexCoordinateJacquetIntegrand_comp {r : ℕ}
    {f : GeneralLinear r ℂ → ℂ} (hf : Continuous f) :
    Measurable fun z : ↥(permutationInversions r (Fin.revPerm : Equiv.Perm (Fin r))⁻¹) → ℂ =>
      kpComplexCoordinateJacquetIntegrand f (fun q => z (kpRevInversionRootEquiv r q)) :=
  ((continuous_kpComplexCoordinateJacquetIntegrand hf).comp
    (continuous_pi fun q => continuous_apply (kpRevInversionRootEquiv r q))).measurable

/-- The local Jacquet integral in the coordinates indexed by `permutationInversions r w₀⁻¹`. -/
theorem integral_kpComplexCoordinateJacquetIntegrand_comp {r : ℕ}
    (f : GeneralLinear r ℂ → ℂ) :
    ∫ z : ↥(permutationInversions r (Fin.revPerm : Equiv.Perm (Fin r))⁻¹) → ℂ,
        kpComplexCoordinateJacquetIntegrand f (fun q => z (kpRevInversionRootEquiv r q))
          ∂(Measure.pi fun _ => complexStandardMeasure.measure) =
      kpComplexCoordinateJacquetIntegral f := by
  have : complexStandardMeasure.measure.IsAddHaarMeasure := complexStandardMeasure.isAddHaar
  have he := measurePreserving_piCongrLeft
    (fun _ : ↥(permutationInversions r (Fin.revPerm : Equiv.Perm (Fin r))⁻¹) =>
      complexStandardMeasure.measure) (kpRevInversionRootEquiv r)
  refine (he.integral_comp' _).symm.trans (integral_congr_ae (ae_of_all _ fun x => ?_))
  change kpComplexCoordinateJacquetIntegrand f
    (fun q => (Equiv.piCongrLeft (fun _ => ℂ) (kpRevInversionRootEquiv r) x)
      (kpRevInversionRootEquiv r q)) = kpComplexCoordinateJacquetIntegrand f x
  simp only [Equiv.piCongrLeft_apply_apply]

variable {K : Type u} [Field K] [NumberField K] [IsTotallyComplex K] {n : ℕ} [NeZero n] {r : ℕ}
  {A : Type w} [CommGroup A]
  {D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A}

local notation "S∞" => kpArchimedeanPlaces K
local notation "W" => permutationInversions r (Fin.revPerm : Equiv.Perm (Fin r))⁻¹
local notation "Place" => NumberField.InfinitePlace K

omit [IsTotallyComplex K] in
/-- Removing the archimedean components does not change the integrality at the finite places. -/
theorem sub_kpPlaceSetIdempotent_smul_mem_integralOutside_iff (Y : W → Adeles K) :
    Y - kpPlaceSetIdempotent S∞ • Y ∈
        integralOutside W (∅ : Finset (Langlands.Global.FinitePlace K)) ↔
      Y ∈ integralOutside W (∅ : Finset (Langlands.Global.FinitePlace K)) := by
  have h : ∀ (v : Langlands.Global.FinitePlace K) (i : W),
      finiteProjection K v ((Y - kpPlaceSetIdempotent S∞ • Y) i) = finiteProjection K v (Y i) := by
    intro v i
    rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, map_sub, map_mul,
      kpPlaceSetIdempotent_archimedeanPlaces,
      show finiteProjection K v ((1, 0) : Adeles K) = 0 from rfl, zero_mul, sub_zero]
  simp only [mem_integralOutside_iff, h]

local notation "S₀" => (∅ : Finset (Langlands.Global.FinitePlace K))

open scoped Classical in
/-- Over a totally complex field and with no selected finite places, the selected-place measure
is the image of the product of the complex measures `|dz ∧ dz̄|` over the complex places. -/
theorem measurePreserving_kpSelectedPlaceMeasure_empty
    (ν₀ : ∀ w : S₀, Measure (FiniteCompletion K w.1))
    (a₀ : {w : NumberField.InfinitePlace K // w.IsReal} → ℝ)
    (b₀ : ∀ w : S₀, FiniteCompletion K w.1) :
    MeasurePreserving (fun z : {w : NumberField.InfinitePlace K // w.IsComplex} → ℂ => ((a₀, z), b₀))
      (Measure.pi fun _ => complexStandardMeasure.measure) (kpSelectedPlaceMeasure ν₀) := by
  have : IsEmpty {w : NumberField.InfinitePlace K // w.IsReal} :=
    ⟨fun w => (NumberField.InfinitePlace.not_isReal_iff_isComplex.mpr
      (IsTotallyComplex.isComplex w.1)) w.2⟩
  have : IsEmpty S₀ := ⟨fun w => Finset.notMem_empty _ w.2⟩
  have : complexStandardMeasure.measure.IsAddHaarMeasure := complexStandardMeasure.isAddHaar
  refine ⟨measurable_prodMk_right.comp measurable_prodMk_left, ?_⟩
  unfold kpSelectedPlaceMeasure
  rw [Measure.pi_of_empty (fun _ => (volume : Measure ℝ)) a₀, Measure.pi_of_empty ν₀ b₀,
    Measure.dirac_prod, Measure.prod_dirac,
    Measure.map_map measurable_prodMk_right measurable_prodMk_left]
  rfl

open scoped Classical in
/-- **The complex factor as a product of local Jacquet integrals.** For a covolume-one Haar
measure `μ`, flat families `F_v` and a family `xb` whose image is `σ(w₀)⁻¹`, the integral of the
complex factor of the Jacquet integrand at `1_∞ · Y` against the indicator of the families that
are integral at every finite place is `c_K^{-|N|} ∏_v J_v(F_v(s_v + ν))`. -/
theorem kpPlaceSetSplitIntegral_kpArchimedeanJacquetFactor
    (μ : @Measure (Adeles K) (borel (Adeles K))) (hμ : IsCovolumeOneAdeleHaar μ)
    {j : KPComplexPlaceLiftFamily D}
    (hsec : ∀ v g, kpComplexPlaceLinearEquiv (IsTotallyComplex.isComplex v) r
      (projection (D.localCocycle (.inr v)) (j v g)) = g)
    (σ : RationalGL K r →* D.cocycle.Extension)
    (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)
    {xb : D.RestrictedLocalCovers}
    (hxb : D.coverMap xb = (σ (GroupScheme.GeneralLinear.permGL K Fin.revPerm))⁻¹)
    {k : Place → Fin r → ℤ} {Fl : Place → (Fin r → ℂ) → GeneralLinear r ℂ → ℂ}
    (hF : ∀ v, IsKPComplexFlatFamily (k v) (Fl v)) (s : Place → Fin r → ℂ) (ν : Fin r → ℂ)
    (ψ : AddChar (Adeles K) Circle)
    (hψ : ∀ (v : Place) (x : InfiniteCompletion K v),
      ψ (HeckeFunctionalEquation.infiniteAdditiveInclusion K v x) =
        complexStandardCharacter (InfinitePlace.Completion.ringEquivComplexOfIsComplex
          (IsTotallyComplex.isComplex v) x)) :
    kpPlaceSetSplitIntegral μ S∞ (kpArchimedeanJacquetFactor j xb (fun v => Fl v (s v)) ν ψ)
        (Set.indicator (integralOutside W S₀) 1) =
      ((kpSelectedPlaceCovolume K)⁻¹ ^ Fintype.card W : ℝ) *
        ∏ v, kpComplexCoordinateJacquetIntegral (Fl v (s v + ν)) := by
  classical
  let : MeasurableSpace (Adeles K) := borel _
  have : BorelSpace (Adeles K) := ⟨rfl⟩
  have : complexStandardMeasure.measure.IsAddHaarMeasure := complexStandardMeasure.isAddHaar
  -- the local integrand at the complex place `w`, in the coordinates indexed by `W`
  have hgm : ∀ w : {w : NumberField.InfinitePlace K // w.IsComplex}, Measurable fun z : W → ℂ =>
      kpComplexCoordinateJacquetIntegrand (Fl w.1 (s w.1 + ν))
        (fun q => z (kpRevInversionRootEquiv r q)) := fun w =>
    measurable_kpComplexCoordinateJacquetIntegrand_comp
      (continuous_of_mem_principalSeries_complex ((hF w.1).1 (s w.1 + ν)))
  have hG : Measurable fun p : W → mixedEmbedding.mixedSpace K × (∀ w : S₀, FiniteCompletion K w.1) =>
      ∏ w : {w : NumberField.InfinitePlace K // w.IsComplex}, kpComplexCoordinateJacquetIntegrand (Fl w.1 (s w.1 + ν))
        (fun q => (p (kpRevInversionRootEquiv r q)).1.2 w) := by
    refine Finset.measurable_prod
      (f := fun (w : {w : NumberField.InfinitePlace K // w.IsComplex}) (p : W → mixedEmbedding.mixedSpace K × (∀ w : S₀, FiniteCompletion K w.1)) =>
        kpComplexCoordinateJacquetIntegrand (Fl w.1 (s w.1 + ν))
          (fun q => (p (kpRevInversionRootEquiv r q)).1.2 w)) Finset.univ fun w _ => ?_
    have hcoord : Measurable fun x : mixedEmbedding.mixedSpace K => x.2 w :=
      ((continuous_apply w).comp continuous_snd).measurable
    have h1 : ∀ i : W, Measurable fun p : W → mixedEmbedding.mixedSpace K ×
        (∀ w : S₀, FiniteCompletion K w.1) => (p i).1 :=
      fun i => measurable_fst.comp (measurable_pi_apply i)
    have h2 : Measurable fun p : W → mixedEmbedding.mixedSpace K ×
        (∀ w : S₀, FiniteCompletion K w.1) => fun i => (p i).1.2 w :=
      Measurable.of_eval fun i => hcoord.comp (h1 i)
    have h3 := (hgm w).comp h2
    exact h3
  have hint : ∀ Y : W → Adeles K,
      kpArchimedeanJacquetFactor j xb (fun v => Fl v (s v)) ν ψ (kpPlaceSetIdempotent S∞ • Y) *
        Set.indicator (integralOutside W S₀) 1 (Y - kpPlaceSetIdempotent S∞ • Y) =
      Set.indicator (integralOutside W S₀)
        (fun Y => ∏ w : {w : NumberField.InfinitePlace K // w.IsComplex}, kpComplexCoordinateJacquetIntegrand (Fl w.1 (s w.1 + ν))
          (fun q => (kpSelectedPlaceCoordinates S₀ (Y (kpRevInversionRootEquiv r q))).1.2 w)) Y := by
    intro Y
    rw [kpArchimedeanJacquetFactor_smul_eq_prod hsec σ hσ hxb hF s ν ψ hψ Y]
    by_cases hY : Y ∈ integralOutside W S₀
    · rw [Set.indicator_of_mem ((sub_kpPlaceSetIdempotent_smul_mem_integralOutside_iff Y).2 hY),
        Set.indicator_of_mem hY, Pi.one_apply, mul_one]
      exact (Fintype.prod_equiv (Equiv.subtypeUnivEquiv fun v => IsTotallyComplex.isComplex v)
        _ _ fun w => rfl).symm
    · rw [Set.indicator_of_notMem
        (mt (sub_kpPlaceSetIdempotent_smul_mem_integralOutside_iff Y).1 hY),
        Set.indicator_of_notMem hY, mul_zero]
  have hsplit : kpPlaceSetSplitIntegral μ S∞
      (kpArchimedeanJacquetFactor j xb (fun v => Fl v (s v)) ν ψ)
        (Set.indicator (integralOutside W S₀) 1) =
      ∫ Y in integralOutside W S₀, (fun p : W → mixedEmbedding.mixedSpace K ×
          (∀ w : S₀, FiniteCompletion K w.1) =>
        ∏ w : {w : NumberField.InfinitePlace K // w.IsComplex}, kpComplexCoordinateJacquetIntegrand (Fl w.1 (s w.1 + ν))
          (fun q => (p (kpRevInversionRootEquiv r q)).1.2 w))
          (fun i => kpSelectedPlaceCoordinates S₀ (Y i)) ∂(Measure.pi fun _ => μ) := by
    unfold kpPlaceSetSplitIntegral
    simp_rw [hint]
    exact integral_indicator (measurableSet_integralOutside S₀)
  -- the selected-place measure with no finite places
  let ν₀ : ∀ w : S₀, Measure (FiniteCompletion K w.1) := fun w => (Finset.notMem_empty _ w.2).elim
  have : ∀ w : S₀, (ν₀ w).IsAddHaarMeasure := fun w => (Finset.notMem_empty _ w.2).elim
  have : ∀ w : S₀, SigmaFinite (ν₀ w) := fun w => (Finset.notMem_empty _ w.2).elim
  have hν₀ : ∀ w : S₀, ν₀ w (w.1.adicCompletionIntegers K) = 1 :=
    fun w => (Finset.notMem_empty _ w.2).elim
  rw [hsplit, kpSetIntegralSelectedPlaceProductHaar hμ ν₀ hν₀ hG]
  have : SigmaFinite (kpSelectedPlaceMeasure ν₀) := by
    unfold kpSelectedPlaceMeasure
    infer_instance
  have hφ := measurePreserving_kpSelectedPlaceMeasure_empty ν₀
    (fun w => ((NumberField.InfinitePlace.not_isReal_iff_isComplex.mpr
      (IsTotallyComplex.isComplex w.1)) w.2).elim)
    (fun w => (Finset.notMem_empty _ w.2).elim)
  have hΦ := measurePreserving_pi (fun _ : W => Measure.pi fun _ : {w : NumberField.InfinitePlace K // w.IsComplex} => complexStandardMeasure.measure)
    (fun _ : W => kpSelectedPlaceMeasure ν₀) (fun _ => hφ)
  rw [← hΦ.map_eq, integral_map hΦ.measurable.aemeasurable hG.aestronglyMeasurable,
    integral_pi_pi_prod_column complexStandardMeasure.measure
      (fun (w : {w : NumberField.InfinitePlace K // w.IsComplex}) (z : W → ℂ) => kpComplexCoordinateJacquetIntegrand (Fl w.1 (s w.1 + ν))
        (fun q => z (kpRevInversionRootEquiv r q))),
    Finset.prod_congr rfl fun w _ => integral_kpComplexCoordinateJacquetIntegrand_comp _]
  congr 1
  exact Fintype.prod_equiv (Equiv.subtypeUnivEquiv fun v => IsTotallyComplex.isComplex v)
    _ _ fun w => rfl

end Integral

end Langlands.KazhdanPatterson
