import Langlands.Covering.KazhdanPatterson.KPComplexSplittingFactors
import Langlands.Covering.KazhdanPatterson.KPArchimedeanPlaceSmooth
import Langlands.Representation.Archimedean.ComplexDuality.GramWeight
import Langlands.Global.ArchimedeanPlaceModel
import Langlands.Representation.Archimedean.GeneralLinear

/-!
# The Borel height of the complex lift and the flat shift

Over a totally complex number field `K`, let `j` be a family of homomorphic sections of the local
covers at the complex places. For complex matrices `x_v = diag(a_v) u_v κ_v` in Iwasawa form, the
Borel height character `h_ν` of the projection of `kpAdelicComplexLift D j x` is
`∏_v ∏_i (|a_{v,i}|²)^{ν_i}`. Combined with the flat shift of complex principal series families,
`F(s + ν)(diag(a) u κ) = ∏_i (|a_i|²)^{ν_i} F(s)(diag(a) u κ)`, this gives
`h_ν(p(kpAdelicComplexLift D j x)) ∏_v F_v(s_v)(x_v) = ∏_v F_v(s_v + ν)(x_v)`.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open NumberField Langlands.Global Langlands.GeneralLinear Langlands.Covering.GenuineAutomorphic
open PrimitiveAdelicHeight Langlands.Archimedean KTheory IsDedekindDomain
open NormalizedTwoCocycle.Extension (inl projection)
open scoped RestrictedProduct NNReal

attribute [local instance] trivialCoefficientAction

universe u w

section Adele

variable {K : Type u} [Field K] [NumberField K]

/-- An adele is determined by its components at all places. -/
theorem kpAdele_ext {a b : Adeles K} (h : ∀ v, kpAdeleEval v a = kpAdeleEval v b) : a = b := by
  apply (kpNumberFieldAdeleEquiv (K := K)).symm.injective
  exact RestrictedProduct.ext _ _ fun v => h v

theorem kpAdelicGLEval_inr_eq_archimedeanCompletionComponent {r : ℕ}
    (v : NumberField.InfinitePlace K) (g : AdelicGL K r) :
    kpAdelicGLEval r (.inr v) g = ArchimedeanPlaceModel.completionComponent v g :=
  Units.ext (Matrix.ext fun _ _ => rfl)

end Adele

section FlatShift

variable {r : ℕ}

/-- **Flat shift.** For a flat family `F` of complex principal series sections and a matrix
`diag(a) u κ` with `κ` unitary, `F(s + ν)(diag(a) u κ) = ∏_i (|a_i|²)^{ν_i} F(s)(diag(a) u κ)`. -/
theorem IsKPComplexFlatFamily.apply_add_iwasawa {k : Fin r → ℤ}
    {F : (Fin r → ℂ) → GeneralLinear r ℂ → ℂ} (hF : IsKPComplexFlatFamily k F)
    (s ν : Fin r → ℂ) (a : Fin r → ℂˣ) (u : upperUnipotent r ℂ) {κ : GeneralLinear r ℂ}
    (hκ : κ ∈ unitaryCompact ℂ r) :
    F (s + ν) ((Iwasawa.diagonalUnits a : GeneralLinear r ℂ) * (u : GeneralLinear r ℂ) * κ) =
      (∏ i, ((‖(a i : ℂ)‖ ^ 2 : ℝ) : ℂ) ^ ν i) *
        F s ((Iwasawa.diagonalUnits a : GeneralLinear r ℂ) * (u : GeneralLinear r ℂ) * κ) := by
  rw [(hF.1 (s + ν)).2 a u κ, (hF.1 s).2 a u κ, hF.2 (s + ν) s κ hκ, ← mul_assoc]
  congr 1
  unfold principalSeriesCharacter
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hi : (i : ℕ) < r := i.2
  have hne : ((‖(a i : ℂ)‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
    have : ‖(a i : ℂ)‖ ≠ 0 := norm_ne_zero_iff.mpr (a i).ne_zero
    exact_mod_cast pow_ne_zero 2 this
  simp only [kpComplexCharacterFamily, hi, dite_true, kpComplexCharacter, Pi.add_apply, Fin.eta]
  rw [Complex.cpow_add _ _ hne]
  ring

end FlatShift

variable {K : Type u} [Field K] [NumberField K] [IsTotallyComplex K] {n : ℕ} [NeZero n] {r : ℕ}
  {A : Type w} [CommGroup A]
  {D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A} {j : KPComplexPlaceLiftFamily D}

local notation "p" => kpNumberFieldAdelicProjection D
local notation "Place" => NumberField.InfinitePlace K

section Components

omit [NeZero n] in
/-- The projection of the splitting of a complex matrix is the corresponding local matrix. -/
theorem projection_kpComplexSplitting_eq_symm
    (hsec : ∀ v g, kpComplexPlaceLinearEquiv (IsTotallyComplex.isComplex v) r
      (projection (D.localCocycle (.inr v)) (j v g)) = g)
    (v : Place) (g : GeneralLinear r ℂ) :
    projection (D.localCocycle (.inr v)) (j v g) =
      (kpComplexPlaceLinearEquiv (IsTotallyComplex.isComplex v) r).symm g := by
  rw [MulEquiv.eq_symm_apply]
  exact hsec v g

/-- The component at a complex place of the projection of the complex lift. -/
theorem kpAdelicGLEval_inr_projection_kpAdelicComplexLift
    (hsec : ∀ v g, kpComplexPlaceLinearEquiv (IsTotallyComplex.isComplex v) r
      (projection (D.localCocycle (.inr v)) (j v g)) = g)
    (x : Place → GeneralLinear r ℂ) (v : Place) :
    kpAdelicGLEval r (.inr v) (p (kpAdelicComplexLift D j x)) =
      (kpComplexPlaceLinearEquiv (IsTotallyComplex.isComplex v) r).symm (x v) := by
  rw [← coverMap_kpComplexLiftFamily_apply, kpAdelicGLEval_projection_coverMap,
    kpComplexLiftFamily_inr]
  exact projection_kpComplexSplitting_eq_symm hsec v (x v)

omit [IsTotallyComplex K] in
/-- The component at a finite place of the projection of the complex lift is `1`. -/
theorem kpAdelicGLEval_inl_projection_kpAdelicComplexLift (x : Place → GeneralLinear r ℂ)
    (w : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    kpAdelicGLEval r (.inl w) (p (kpAdelicComplexLift D j x)) = 1 := by
  rw [← coverMap_kpComplexLiftFamily_apply, kpAdelicGLEval_projection_coverMap,
    kpComplexLiftFamily_inl]
  rfl

open scoped Classical in
/-- The projection of the local embedding of a splitting is the archimedean place inclusion. -/
theorem projection_localEmbedding_kpComplexSplitting
    (hsec : ∀ v g, kpComplexPlaceLinearEquiv (IsTotallyComplex.isComplex v) r
      (projection (D.localCocycle (.inr v)) (j v g)) = g)
    (v : Place) (g : GeneralLinear r ℂ) :
    p (D.localEmbedding (.inr v) (j v g)) =
      (ArchimedeanPlaceModel.ofIsComplex (IsTotallyComplex.isComplex v)).inclusion r g := by
  classical
  set P := ArchimedeanPlaceModel.ofIsComplex (IsTotallyComplex.isComplex v)
  apply kpAdelicGL_ext
  intro q
  cases q with
  | inl q =>
    rw [kpAdelicGLEval_projection_localEmbedding_of_ne D (by simp)]
    exact (kpAdelicGLEval_ofInfinite_inl q _).symm
  | inr q =>
    rcases eq_or_ne q v with rfl | hq
    · rw [kpAdelicGLEval_projection_localEmbedding_self]
      apply Units.ext
      ext i k
      apply P.ringEquiv.injective
      exact (congrArg (fun z : GeneralLinear r ℂ => z i k) (hsec q g)).trans
        (congrArg (fun z : GeneralLinear r ℂ => z i k) (P.component_inclusion g)).symm
    · rw [kpAdelicGLEval_projection_localEmbedding_of_ne D (fun h => hq (Sum.inr.inj h)),
        kpAdelicGLEval_inr_eq_archimedeanCompletionComponent,
        P.completionComponent_inclusion_of_ne _ hq]
      rfl

/-- The projection of the complex lift of unitary matrices lies in the standard compact
subgroup. -/
theorem projection_kpAdelicComplexLift_mem_standardCompact
    (hsec : ∀ v g, kpComplexPlaceLinearEquiv (IsTotallyComplex.isComplex v) r
      (projection (D.localCocycle (.inr v)) (j v g)) = g)
    {κ : Place → GeneralLinear r ℂ} (hκ : ∀ v, κ v ∈ unitaryCompact ℂ r) :
    p (kpAdelicComplexLift D j κ) ∈ standardCompact K r := by
  classical
  have h : kpAdelicComplexLift D j κ ∈ (standardCompact K r).comap p := by
    rw [kpAdelicComplexLift, MonoidHom.noncommPiCoprod_apply]
    apply Subgroup.noncommProd_mem
    intro v _
    change p (D.localEmbedding (.inr v) (j v (κ v))) ∈ standardCompact K r
    rw [projection_localEmbedding_kpComplexSplitting hsec]
    exact ArchimedeanPlaceModel.inclusion_mem_standardCompact _ (hκ v)
  exact h

end Components

section Height

/-- The Iwasawa norms of the projection of the complex lift of `diag(a_v) u_v κ_v`. -/
theorem iwasawaNorm_projection_kpAdelicComplexLift
    (hsec : ∀ v g, kpComplexPlaceLinearEquiv (IsTotallyComplex.isComplex v) r
      (projection (D.localCocycle (.inr v)) (j v g)) = g)
    (a : Place → Fin r → ℂˣ) (u : Place → upperUnipotent r ℂ) {κ : Place → GeneralLinear r ℂ}
    (hκ : ∀ v, κ v ∈ unitaryCompact ℂ r) (i : Fin r) :
    ((iwasawaNorm K r i (p (kpAdelicComplexLift D j fun v =>
        (Iwasawa.diagonalUnits (a v) : GeneralLinear r ℂ) * (u v : GeneralLinear r ℂ) * κ v)) :
          ℝ≥0) : ℝ) =
      ∏ v, ‖(a v i : ℂ)‖ ^ 2 := by
  set b : Place → GeneralLinear r ℂ :=
    fun v => (Iwasawa.diagonalUnits (a v) : GeneralLinear r ℂ) * (u v : GeneralLinear r ℂ)
  have hx : (fun v => (Iwasawa.diagonalUnits (a v) : GeneralLinear r ℂ) *
      (u v : GeneralLinear r ℂ) * κ v) = b * κ := rfl
  have hentry : ∀ v (i k : Fin r), ((b v : GeneralLinear r ℂ) : Matrix (Fin r) (Fin r) ℂ) i k =
      (a v i : ℂ) * ((u v : GeneralLinear r ℂ) : Matrix (Fin r) (Fin r) ℂ) i k := by
    intro v i k
    change ((Iwasawa.diagonalUnits (a v)).val * (u v : GeneralLinear r ℂ).val) i k = _
    rw [Iwasawa.diagonalUnits_val, Matrix.diagonal_mul]
  set β := p (kpAdelicComplexLift D j b)
  have hβeval : ∀ (v : Place) (i k : Fin r), kpAdeleEval (.inr v) ((β : Matrix _ _ _) i k) =
      (InfinitePlace.Completion.ringEquivComplexOfIsComplex
        (IsTotallyComplex.isComplex v)).symm ((b v : Matrix (Fin r) (Fin r) ℂ) i k) := by
    intro v i k
    rw [← kpAdelicGLEval_apply_val, kpAdelicGLEval_inr_projection_kpAdelicComplexLift hsec]
    rfl
  have hβfin : ∀ (w : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (i k : Fin r),
      kpAdeleEval (.inl w) ((β : Matrix _ _ _) i k) = if i = k then 1 else 0 := by
    intro w i k
    rw [← kpAdelicGLEval_apply_val, kpAdelicGLEval_inl_projection_kpAdelicComplexLift,
      Units.val_one, Matrix.one_apply]
  have hβ : β ∈ upperTriangularSubgroup r (Adeles K) := by
    intro i k hki
    apply kpAdele_ext
    rintro (w | v)
    · rw [hβfin, map_zero]
      exact ite_eq_right_iff.mpr fun h => absurd h (ne_of_gt hki)
    · rw [hβeval, hentry, ((mem_upperUnipotent_iff r ℂ _).mp (u v).property).1 i k hki, mul_zero,
        map_zero, map_zero]
      rfl
  have hκ' := projection_kpAdelicComplexLift_mem_standardCompact hsec hκ
  rw [hx, map_mul, map_mul]
  have he := iwasawaNorm_borel_mul_compact K r i ⟨β, hβ⟩ ⟨_, hκ'⟩
  change iwasawaNorm K r i (β * p (kpAdelicComplexLift D j κ)) = _ at he
  rw [he]
  change ((IdeleAbsoluteValue.full K (upperTriangularDiagonal K r ⟨β, hβ⟩ i) : ℝ≥0) : ℝ) = _
  rw [IdeleAbsoluteValue.coe_full]
  have hfin : ∏ᶠ w, ‖((upperTriangularDiagonal K r ⟨β, hβ⟩ i).val.2 w)‖ = 1 := by
    refine finprod_eq_one_of_forall_eq_one fun w => ?_
    have h1 := hβfin w i i
    simp only [↓reduceIte] at h1
    have hw : finitePlaceCompletionRingEquiv w
        (kpAdeleEval (.inl w) ((β : Matrix (Fin r) (Fin r) (Adeles K)) i i)) =
          ((β : Matrix (Fin r) (Fin r) (Adeles K)) i i).2 w :=
      RingEquiv.apply_symm_apply (finitePlaceCompletionRingEquiv w) _
    rw [h1] at hw
    change ‖((β : Matrix (Fin r) (Fin r) (Adeles K)) i i).2 w‖ = 1
    rw [← hw]
    exact (congrArg norm (map_one (finitePlaceCompletionRingEquiv w))).trans norm_one
  rw [hfin, mul_one]
  refine Finset.prod_congr rfl fun v _ => ?_
  have h1 := hβeval v i i
  rw [hentry, ((mem_upperUnipotent_iff r ℂ _).mp (u v).property).2 i, mul_one] at h1
  have hnorm : ‖(InfinitePlace.Completion.ringEquivComplexOfIsComplex
      (IsTotallyComplex.isComplex v)).symm (a v i : ℂ)‖ = ‖(a v i : ℂ)‖ :=
    (ArchimedeanPlaceModel.ofIsComplex
      (IsTotallyComplex.isComplex v)).isometry_ringEquiv_symm.norm_map_of_map_zero (map_zero _) _
  have h2 : ((β : Matrix (Fin r) (Fin r) (Adeles K)) i i).1 v =
      (InfinitePlace.Completion.ringEquivComplexOfIsComplex
        (IsTotallyComplex.isComplex v)).symm (a v i : ℂ) := h1
  change ‖((β : Matrix (Fin r) (Fin r) (Adeles K)) i i).1 v‖ ^ v.mult = _
  rw [h2, (IsTotallyComplex.isComplex v).mult_eq_two, hnorm]

/-- The Borel height character of the projection of the complex lift of `diag(a_v) u_v κ_v`. -/
theorem borelIwasawaHeightCharacter_projection_kpAdelicComplexLift
    (hsec : ∀ v g, kpComplexPlaceLinearEquiv (IsTotallyComplex.isComplex v) r
      (projection (D.localCocycle (.inr v)) (j v g)) = g)
    (a : Place → Fin r → ℂˣ) (u : Place → upperUnipotent r ℂ) {κ : Place → GeneralLinear r ℂ}
    (hκ : ∀ v, κ v ∈ unitaryCompact ℂ r) (ν : Fin r → ℂ) :
    borelIwasawaHeightCharacter ν (p (kpAdelicComplexLift D j fun v =>
        (Iwasawa.diagonalUnits (a v) : GeneralLinear r ℂ) * (u v : GeneralLinear r ℂ) * κ v)) =
      ∏ v, ∏ i, ((‖(a v i : ℂ)‖ ^ 2 : ℝ) : ℂ) ^ ν i := by
  rw [borelIwasawaHeightCharacter]
  simp_rw [iwasawaNorm_projection_kpAdelicComplexLift hsec a u hκ]
  rw [Finset.prod_comm, Complex.exp_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hpos : ∀ v : Place, 0 < ‖(a v i : ℂ)‖ ^ 2 := fun v =>
    pow_pos (norm_pos_iff.mpr (a v i).ne_zero) 2
  rw [Real.log_prod (fun v _ => (hpos v).ne'), Complex.ofReal_sum, Finset.sum_mul,
    Complex.exp_sum]
  refine Finset.prod_congr rfl fun v _ => ?_
  have hne : ((‖(a v i : ℂ)‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (hpos v).ne'
  rw [Complex.cpow_def_of_ne_zero hne, Complex.ofReal_log (hpos v).le]

end Height

/-- **Flat shift of the complex components.** For flat families `F_v` of complex principal series
sections, `h_ν(p(kpAdelicComplexLift D j x)) ∏_v F_v(s_v)(x_v) = ∏_v F_v(s_v + ν)(x_v)`. -/
theorem borelIwasawaHeightCharacter_mul_prod_flat
    (hsec : ∀ v g, kpComplexPlaceLinearEquiv (IsTotallyComplex.isComplex v) r
      (projection (D.localCocycle (.inr v)) (j v g)) = g)
    {k : Place → Fin r → ℤ} {F : Place → (Fin r → ℂ) → GeneralLinear r ℂ → ℂ}
    (hF : ∀ v, IsKPComplexFlatFamily (k v) (F v)) (s : Place → Fin r → ℂ) (ν : Fin r → ℂ)
    (x : Place → GeneralLinear r ℂ) :
    borelIwasawaHeightCharacter ν (p (kpAdelicComplexLift D j x)) * ∏ v, F v (s v) (x v) =
      ∏ v, F v (s v + ν) (x v) := by
  choose a u κ hκ hx using fun v =>
    Langlands.Archimedean.ComplexDuality.exists_diagonalUnits_mul_upperUnipotent_mul_unitary (x v)
  have hx' : x = fun v =>
      (Iwasawa.diagonalUnits (a v) : GeneralLinear r ℂ) * (u v : GeneralLinear r ℂ) * κ v :=
    funext hx
  rw [hx', borelIwasawaHeightCharacter_projection_kpAdelicComplexLift hsec a u hκ ν,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [(hF v).apply_add_iwasawa (s v) ν (a v) (u v) (hκ v)]

end Langlands.KazhdanPatterson
