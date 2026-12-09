import Langlands.Covering.KazhdanPatterson.KPThetaWhittakerPlaceSplittingStatement
import Langlands.Covering.KazhdanPatterson.KPPlaceSetJacquetSwap
import Langlands.Covering.KazhdanPatterson.KPStarSectionDomination
import Langlands.Covering.KazhdanPatterson.KPMaximalAbelianSphericalFactors
import Langlands.Covering.KazhdanPatterson.KPAdelePlaceHaarSplitting
import Langlands.Covering.KazhdanPatterson.KPPlaceSetTorusCosets

/-!
# The splitting of the Jacquet integral at an added place

This module proves `KPThetaWhittakerPlaceSplittingStatement`: on the number field cover built from
the Hilbert symbol, with an injective central character `ε` and a covolume-one Haar measure `μ`,
`Λ_{S ∪ {v}}(η ι_v(u), f) = Λ_S(η, f) J_v(u)` for every large finite set `S` of places, every place
`v ∉ S` and the data of `KPThetaWhittakerPlaceSplittingProperties`.

The integrals `Λ` are integrals over the coordinates `Y` of the unipotent radical, and the
integrand at `Y` is `f(x x_b x_Y) ψ̄(∑ Y_{i,i+1})`, where `x` is a family with image `η ι_v(u)`,
`x_b` a family with image `σ(w₀)⁻¹` and `x_Y` the family of local unipotent lifts. For a pure
tensor `f(x) = ∏_w F_w(x_w)` the integrand is a product `G(Y) h(Y_v)` of a function `G` that does
not see the components of `Y` at `v` and of a function `h` of these components
(`kpPlaceSetWhittakerIntegral_insert_eq_mul`), and the splitting of a Haar measure on `𝔸_K` at one
finite place (`integral_mul_kpAdeleEval_eq`) gives
`∫ G(Y) h(Y_v) dY = (∫ G(Y) 1_{𝒪_v}(Y_v) dY) ∫ h`. The first factor is `Λ_S(η, f)`: when the
components `Y_v` are integral, the local factor of the integrand at `v` is `1`, since `ψ` is trivial
on `𝒪_v` embedded at `v` and the component at `v` of `x x_b x_Y` lies in the lifted level. The
second factor is the local Jacquet integral `J_v(u)` of `F_v`, which is the normalized spherical
vector by `kpNumberField_eq_kpLocalSphericalVector_of_pureTensor`.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter _root_.MeasureTheory Langlands.Global Langlands.Covering.GenuineAutomorphic
open Langlands.GeneralLinear Langlands.Automorphic NumberField IsDedekindDomain
open KTheory GlobalClassFieldTheory.Reciprocity
open NormalizedTwoCocycle.Extension (projection inl sectionMap)
open Langlands.Global.AdelicBlockDeterminantCharacter (parabolicHalfCharacter)

attribute [local instance] trivialCoefficientAction

universe u w

section Coordinates

variable {r : ℕ}

/-- The Weyl inversion matrix commutes with an additive map applied to the coordinates. -/
theorem weylInversionMatrix_apply_map {R S : Type*} [AddZeroClass R] [AddZeroClass S]
    (g : R →+ S) (w : Equiv.Perm (Fin r)) (Y : permutationInversions r w⁻¹ → R) (i j : Fin r) :
    weylInversionMatrix w (fun q => g (Y q)) i j = g (weylInversionMatrix w Y i j) := by
  simp only [weylInversionMatrix, Matrix.of_apply]
  split_ifs <;> simp

/-- The sum of the entries just above the diagonal commutes with an additive map applied to the
coordinates. -/
theorem simpleRootEntrySum_weylInversionMatrix_map {R S : Type*} [AddCommMonoid R]
    [AddCommMonoid S] (g : R →+ S) (w : Equiv.Perm (Fin r))
    (Y : permutationInversions r w⁻¹ → R) :
    simpleRootEntrySum (weylInversionMatrix w fun q => g (Y q)) =
      g (simpleRootEntrySum (weylInversionMatrix w Y)) := by
  unfold simpleRootEntrySum
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [weylInversionMatrix_apply_map]
  split_ifs <;> simp

/-- The sum of the entries just above the diagonal of a Weyl inversion matrix with coordinates in
a subring lies in the subring. -/
theorem simpleRootEntrySum_weylInversionMatrix_mem {R : Type*} [CommRing R] (T : Subring R)
    (w : Equiv.Perm (Fin r)) (Y : permutationInversions r w⁻¹ → R) (hY : ∀ q, Y q ∈ T) :
    simpleRootEntrySum (weylInversionMatrix w Y) ∈ T := by
  unfold simpleRootEntrySum
  refine sum_mem fun i _ => sum_mem fun j _ => ?_
  split_ifs
  · simp only [weylInversionMatrix, Matrix.of_apply]
    split_ifs
    · exact hY _
    · exact zero_mem _
  · exact zero_mem _

end Coordinates

section Cover

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ} {A : Type w}
  [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A)
  (hA : ∀ a : A, a ^ n = 1)

local notation "V" => KTheory.NumberFieldPlace K
local notation "F" => KTheory.placeCompletion K
local notation "O" => kpNumberFieldIntegralRings (K := K)
local notation "W" => permutationInversions r (Fin.revPerm : Equiv.Perm (Fin r))⁻¹

/-- The component at a place of the family of local unipotent lifts of the coordinates `Y` is the
local lift of the components of `Y` at that place. -/
theorem kpWeylUnipotentFamily_apply (Y : W → Adeles K) (v : V) :
    kpWeylUnipotentFamily D hA Y v =
      kpLocalUpperUnipotentLift D hA v
        (weylInversionUnipotent Fin.revPerm fun q => kpAdeleEval v (Y q)) := by
  rw [kpWeylUnipotentFamily, kpUnipotentLocalFamily_apply]
  congr 1
  apply unitriangularEntryEquiv.injective
  funext ij
  have hij := ij.2
  rw [unitriangularEntryEquiv_apply, unitriangularEntryEquiv_apply, kpUpperUnipotentEval_val,
    kpAdelicGLEval_apply_val, borelMatrixUpperUnipotent,
    unitriangularEntryEquiv_symm_apply_upper _ hij, weylInversionUnipotent_val,
    Matrix.add_apply, Matrix.one_apply_ne (ne_of_lt hij), zero_add]
  exact (weylInversionMatrix_apply_map (kpAdeleEval v).toAddMonoidHom Fin.revPerm Y _ _).symm

/-- Adding an adele supported at `v` does not change the component at another place `w`. -/
theorem kpAdeleEval_add_kpAdeleSingle_of_ne (y : Adeles K) {v w : V} (b : F v) (hw : w ≠ v) :
    kpAdeleEval w (y + kpAdeleSingle v b) = kpAdeleEval w y := by
  classical
  rw [map_add, kpAdeleEval_kpAdeleSingle]
  convert add_zero (kpAdeleEval w y)
  exact Pi.single_eq_of_ne hw _

/-- Adding adeles supported at `v` to the coordinates does not change the components of the family
of local unipotent lifts at the other places. -/
theorem kpWeylUnipotentFamily_add_kpAdeleSingle_apply_of_ne (Y : W → Adeles K) {v w : V}
    (b : W → F v) (hw : w ≠ v) :
    kpWeylUnipotentFamily D hA (Y + fun q => kpAdeleSingle v (b q)) w =
      kpWeylUnipotentFamily D hA Y w := by
  rw [kpWeylUnipotentFamily_apply, kpWeylUnipotentFamily_apply]
  congr 2
  funext q
  rw [Pi.add_apply, kpAdeleEval_add_kpAdeleSingle_of_ne _ _ hw]

/-- At a tame place where the coordinates are integral, the family of local unipotent lifts lies
in the lifted level. -/
theorem kpWeylUnipotentFamily_apply_mem_liftedLevel {v : V}
    (hv : v ∈ kpNumberFieldTamePlaces n) (Y : W → Adeles K)
    (hY : ∀ q, kpAdeleEval v (Y q) ∈ O v) :
    kpWeylUnipotentFamily D hA Y v ∈ D.liftedLevel v := by
  refine kpUnipotentLocalFamily_mem_liftedLevel D hA hv _ fun i j hij => ?_
  rw [borelMatrixUpperUnipotent, unitriangularEntryEquiv_symm_apply_upper _ hij]
  simp only [weylInversionMatrix, Matrix.of_apply]
  split_ifs
  · exact hY _
  · rw [map_zero]
    exact zero_mem _

/-- The character `ψ̄(∑ Y_{i,i+1})` splits as the same character of the coordinates with the
components at `v` removed, times `ψ_v̄` of the sum of the components at `v`. -/
theorem psi_simpleRootEntrySum_eq_mul (ψ : AddChar (Adeles K) Circle) (v : V) (Y : W → Adeles K) :
    ((ψ (-simpleRootEntrySum (weylInversionMatrix Fin.revPerm Y)) : Circle) : ℂ) =
      ((ψ (-simpleRootEntrySum (weylInversionMatrix Fin.revPerm
          (Y - fun q => kpAdeleSingle v (kpAdeleEval v (Y q))))) : Circle) : ℂ) *
        (((ψ.compAddMonoidHom (kpAdeleSingle v))
          (-simpleRootEntrySum (weylInversionMatrix Fin.revPerm
            fun q => kpAdeleEval v (Y q))) : Circle) : ℂ) := by
  conv_lhs => rw [← sub_add_cancel Y fun q => kpAdeleSingle v (kpAdeleEval v (Y q))]
  rw [weylInversionMatrix_add, simpleRootEntrySum_add, neg_add, AddChar.map_add_eq_mul,
    Circle.coe_mul, simpleRootEntrySum_weylInversionMatrix_map (kpAdeleSingle v), ← map_neg]
  rfl

omit [NeZero n] in
/-- At a tame place the permutation matrix of the longest permutation lies in the level
`GL_r(𝒪_v)`. -/
theorem permGL_mem_adelicTameLinearLevel {v : V} (hv : v ∈ kpNumberFieldTamePlaces n) :
    GroupScheme.GeneralLinear.permGL (F v) (Fin.revPerm : Equiv.Perm (Fin r)) ∈
      adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K)) (kpNumberFieldTamePlaces n) r v := by
  rw [adelicTameLinearLevel, ite_eq_left hv, GeneralLinearGroup.mem_integralSubgroup]
  constructor
  · intro i j
    show (if i = Fin.revPerm j then (1 : F v) else 0) ∈ O v
    split_ifs
    · exact one_mem _
    · exact zero_mem _
  · intro i j
    show (if i = (Fin.revPerm : Equiv.Perm (Fin r))⁻¹ j then (1 : F v) else 0) ∈ O v
    split_ifs
    · exact one_mem _
    · exact zero_mem _

omit [NeZero n] in
/-- At a tame place, an element of the lifted level whose image is `w₀⁻¹` is `s_v(w₀)⁻¹`. -/
theorem eq_inv_sectionMap_permGL_of_mem_liftedLevel {v : V} (hv : v ∈ kpNumberFieldTamePlaces n)
    (y : (D.localCocycle v).Extension) (hy : y ∈ D.liftedLevel v)
    (hright : y.right =
      (GroupScheme.GeneralLinear.permGL (F v) (Fin.revPerm : Equiv.Perm (Fin r)))⁻¹) :
    y = (sectionMap (D.localCocycle v)
      (GroupScheme.GeneralLinear.permGL (F v) (Fin.revPerm : Equiv.Perm (Fin r))))⁻¹ := by
  have hs : sectionMap (D.localCocycle v)
      (GroupScheme.GeneralLinear.permGL (F v) (Fin.revPerm : Equiv.Perm (Fin r))) ∈
        D.liftedLevel v :=
    (D.mem_liftedLevel_iff _ _).mpr ⟨rfl, permGL_mem_adelicTameLinearLevel hv⟩
  have h1 := ((D.mem_liftedLevel_iff _ _).mp hy).1
  have h2 := ((D.mem_liftedLevel_iff _ _).mp (inv_mem hs)).1
  apply NormalizedTwoCocycle.Extension.ext
  · rw [h1, h2]
  · rw [hright, NormalizedTwoCocycle.Extension.inv_right,
      NormalizedTwoCocycle.Extension.sectionMap_right]

/-- **Splitting of the Jacquet integral at an added finite place.** Let `p` be a tame finite place
outside a finite set `S` of places, `S'` the set `S ∪ {p}`, `ψ` a character of `𝔸_K` trivial on
`𝒪_p` embedded at `p` and `μ_p` a Haar measure on `K_p` with `μ_p(𝒪_p) = 1`. Let
`f(D.coverMap y) = ∏_w Φ_w(y_w)` with `Φ_w = 1` on the lifted level outside `S`, `x_b` a family with
image `σ(w₀)⁻¹` and component `s_p(w₀)⁻¹` at `p` in the lifted level, and `x` a family in the
lifted level outside `S` whose component at `p` is absorbed by `Φ_p` on the left. Then
`Λ_{S'}(D.coverMap x · ι_p(u), f) = Λ_S(D.coverMap x, f) J_p(u)`, with `J_p` the local Jacquet
integral of `Φ_p` for `ψ_p = ψ ∘ kpAdeleSingle p` and `μ_p`. -/
theorem kpPlaceSetWhittakerIntegral_insert_eq_mul [DecidableEq V]
    [∀ v, TopologicalSpace (D.localCocycle v).Extension]
    [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
    (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
    (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
    (σ : RationalGL K r →* D.cocycle.Extension)
    (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)
    (μ : @Measure (Adeles K) (borel (Adeles K)))
    (hμ : @Measure.IsAddHaarMeasure (Adeles K) _ _ (borel (Adeles K)) μ)
    (p : HeightOneSpectrum (𝓞 K)) (hp : (Sum.inl p : V) ∈ kpNumberFieldTamePlaces n)
    (μv : @Measure (F (Sum.inl p)) (borel (F (Sum.inl p))))
    (hμv : IsKPPlaceHaar (Sum.inl p) μv) (ψ : AddChar (Adeles K) Circle)
    (hψ : ∀ c ∈ O (Sum.inl p), ψ (kpAdeleSingle (Sum.inl p) c) = 1)
    {S S' : Finset V} (hSt : ∀ w ∉ S, w ∈ kpNumberFieldTamePlaces n)
    (hpS : (Sum.inl p : V) ∉ S) (hS' : ∀ w, w ∈ S' ↔ w = Sum.inl p ∨ w ∈ S)
    (f : D.cocycle.Extension → ℂ) (Φ : ∀ w, (D.localCocycle w).Extension → ℂ)
    (hΦ : ∀ w ∉ S, ∀ k ∈ D.liftedLevel w, Φ w k = 1)
    (hf : ∀ y : D.RestrictedLocalCovers, f (D.coverMap y) = ∏ᶠ w, Φ w (y w))
    (x xb : D.RestrictedLocalCovers)
    (hxb : D.coverMap xb = (σ (GroupScheme.GeneralLinear.permGL K Fin.revPerm))⁻¹)
    (hxbp : xb (Sum.inl p) = (sectionMap (D.localCocycle (Sum.inl p))
      (GroupScheme.GeneralLinear.permGL (F (Sum.inl p)) Fin.revPerm))⁻¹)
    (hxbL : xb (Sum.inl p) ∈ D.liftedLevel (Sum.inl p))
    (hxS : ∀ w ∉ S, x w ∈ D.liftedLevel w)
    (hxp : ∀ g, Φ (Sum.inl p) (x (Sum.inl p) * g) = Φ (Sum.inl p) g)
    (u : (D.localCocycle (Sum.inl p)).Extension) :
    letI := D.adelicTopology
    kpPlaceSetWhittakerIntegral (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) μ ψ
        (kpPlaceSetCover D S' : Set D.cocycle.Extension) f
        (D.coverMap x * D.localEmbedding (Sum.inl p) u) =
      kpPlaceSetWhittakerIntegral (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) μ ψ
          (kpPlaceSetCover D S : Set D.cocycle.Extension) f (D.coverMap x) *
        kpLocalJacquetIntegral D hA (Sum.inl p) μv (ψ.compAddMonoidHom (kpAdeleSingle (Sum.inl p)))
          (Φ (Sum.inl p)) u := by
  let := D.adelicTopology
  let : MeasurableSpace (Adeles K) := borel (Adeles K)
  have : BorelSpace (Adeles K) := ⟨rfl⟩
  have hS'S : ∀ w ∉ S', w ∉ S := fun w hw h => hw ((hS' w).mpr (Or.inr h))
  have hS't : ∀ w ∉ S', w ∈ kpNumberFieldTamePlaces n := fun w hw => hSt w (hS'S w hw)
  have hS'p : ∀ w ∉ S', w ≠ Sum.inl p := fun w hw h => hw ((hS' w).mpr (Or.inl h))
  let G : Set (W → Adeles K) :=
    {Y | D.coverMap (kpWeylUnipotentFamily D hA Y) ∈ kpPlaceSetCover D S}
  let G' : Set (W → Adeles K) :=
    {Y | D.coverMap (kpWeylUnipotentFamily D hA Y) ∈ kpPlaceSetCover D S'}
  let P : (W → Adeles K) → ℂ := fun Y =>
    ∏ᶠ (w) (_ : w ≠ Sum.inl p), Φ w ((x * xb * kpWeylUnipotentFamily D hA Y) w)
  let Ψ : (W → Adeles K) → ℂ := fun Y =>
    ((ψ (-simpleRootEntrySum (weylInversionMatrix Fin.revPerm
      (Y - fun q => kpAdeleSingle (Sum.inl p) (kpAdeleEval (Sum.inl p) (Y q))))) : Circle) : ℂ)
  let g : (W → Adeles K) → ℂ := fun Y => G'.indicator 1 Y * P Y * Ψ Y
  let h : (W → F (Sum.inl p)) → ℂ := fun c =>
    Φ (Sum.inl p) (u * (sectionMap (D.localCocycle (Sum.inl p))
        (GroupScheme.GeneralLinear.permGL (F (Sum.inl p)) Fin.revPerm))⁻¹ *
      kpLocalUpperUnipotentLift D hA (Sum.inl p) (weylInversionUnipotent Fin.revPerm c)) *
    (((ψ.compAddMonoidHom (kpAdeleSingle (Sum.inl p)))
      (-simpleRootEntrySum (weylInversionMatrix Fin.revPerm c)) : Circle) : ℂ)
  have hG : ∀ Y, Y ∈ G ↔ ∀ w ∉ S, ∀ q, kpAdeleEval w (Y q) ∈ O w :=
    coverMap_kpWeylUnipotentFamily_mem_kpPlaceSetCover_iff D hA hSt
  have hG' : ∀ Y, Y ∈ G' ↔ ∀ w ∉ S', ∀ q, kpAdeleEval w (Y q) ∈ O w :=
    coverMap_kpWeylUnipotentFamily_mem_kpPlaceSetCover_iff D hA hS't
  have hGG' : ∀ Y, Y ∈ G ↔ Y ∈ G' ∧ ∀ q, kpAdeleEval (Sum.inl p) (Y q) ∈ O (Sum.inl p) := by
    intro Y
    rw [hG, hG']
    constructor
    · intro hY
      exact ⟨fun w hw => hY w (hS'S w hw), hY _ hpS⟩
    · rintro ⟨hY, hYp⟩ w hw
      by_cases hwp : w = Sum.inl p
      · subst hwp
        exact hYp
      · exact hY w fun h => ((hS' w).mp h).elim hwp hw
  have hset : ∀ T : Finset V, {Y : W → Adeles K | borelUnipotentLift
      (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) (weylInversionMatrix Fin.revPerm Y) ∈
      (kpPlaceSetCover D T : Set D.cocycle.Extension)} =
      {Y | D.coverMap (kpWeylUnipotentFamily D hA Y) ∈ kpPlaceSetCover D T} := by
    intro T
    ext Y
    simp only [Set.mem_ofPred_eq, SetLike.mem_coe,
      borelUnipotentLift_eq_coverMap_kpUnipotentLocalFamily D hA hOpen hπ σ hσ]
    rfl
  have hsplit : ∀ z : D.RestrictedLocalCovers, f (D.coverMap z) =
      Φ (Sum.inl p) (z (Sum.inl p)) * ∏ᶠ (w) (_ : w ≠ Sum.inl p), Φ w (z w) := by
    intro z
    rw [hf, mul_finprod_cond_ne (Sum.inl p)
      (RestrictedProductCocycleData.finite_mulSupport_of_eq_one_off Φ S.finite_toSet hΦ z)]
  have hLeft : D.coverMap x * D.localEmbedding (Sum.inl p) u =
      D.coverMap (x * RestrictedProduct.mulSingle D.liftedLevel (Sum.inl p) u) := by
    rw [map_mul]
    rfl
  have hPx : ∀ Y, ∏ᶠ (w) (_ : w ≠ Sum.inl p),
      Φ w ((x * RestrictedProduct.mulSingle D.liftedLevel (Sum.inl p) u * xb *
        kpWeylUnipotentFamily D hA Y) w) = P Y := by
    intro Y
    refine finprod_congr fun w => finprod_congr fun hw => ?_
    rw [RestrictedProduct.mul_apply, RestrictedProduct.mul_apply, RestrictedProduct.mul_apply,
      RestrictedProduct.mulSingle_eq_of_ne _ _ hw, mul_one]
    rfl
  have hΦp : ∀ Y, Φ (Sum.inl p) ((x * RestrictedProduct.mulSingle D.liftedLevel (Sum.inl p) u *
      xb * kpWeylUnipotentFamily D hA Y) (Sum.inl p)) =
      Φ (Sum.inl p) (u * (sectionMap (D.localCocycle (Sum.inl p))
        (GroupScheme.GeneralLinear.permGL (F (Sum.inl p)) Fin.revPerm))⁻¹ *
        kpLocalUpperUnipotentLift D hA (Sum.inl p)
          (weylInversionUnipotent Fin.revPerm fun q => kpAdeleEval (Sum.inl p) (Y q))) := by
    intro Y
    rw [RestrictedProduct.mul_apply, RestrictedProduct.mul_apply, RestrictedProduct.mul_apply,
      RestrictedProduct.mulSingle_eq_same, kpWeylUnipotentFamily_apply, hxbp, mul_assoc,
      mul_assoc, hxp, ← mul_assoc]
  have hL : kpPlaceSetWhittakerIntegral (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) μ ψ
      (kpPlaceSetCover D S' : Set D.cocycle.Extension) f
      (D.coverMap x * D.localEmbedding (Sum.inl p) u) =
      ∫ Y, g Y * h (fun q => kpAdeleEval (Sum.inl p) (Y q)) ∂(Measure.pi fun _ => μ) := by
    rw [hLeft, kpPlaceSetWhittakerIntegral_eq_setIntegral, hset S',
      ← integral_indicator (measurableSet_coverMap_kpWeylUnipotentFamily_mem D hA hS't)]
    congr 1
    funext Y
    by_cases hY : Y ∈ G'
    · rw [Set.indicator_of_mem hY, kpJacquetIntegrand_coverMap D hA hOpen hπ σ hσ ψ f _ xb hxb Y,
        hsplit, psi_simpleRootEntrySum_eq_mul ψ (Sum.inl p) Y, hPx, hΦp]
      show _ = G'.indicator 1 Y * P Y * Ψ Y * h _
      rw [Set.indicator_of_mem hY, Pi.one_apply]
      ring
    · rw [Set.indicator_of_notMem hY]
      show (0 : ℂ) = G'.indicator 1 Y * P Y * Ψ Y * h _
      rw [Set.indicator_of_notMem hY, zero_mul, zero_mul, zero_mul]
  have hR : kpPlaceSetWhittakerIntegral (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) μ ψ
      (kpPlaceSetCover D S : Set D.cocycle.Extension) f (D.coverMap x) =
      ∫ Y, g Y * (Set.univ.pi fun _ => (O (Sum.inl p) : Set (F (Sum.inl p)))).indicator 1
        (fun q => kpAdeleEval (Sum.inl p) (Y q)) ∂(Measure.pi fun _ => μ) := by
    rw [kpPlaceSetWhittakerIntegral_eq_setIntegral, hset S,
      ← integral_indicator (measurableSet_coverMap_kpWeylUnipotentFamily_mem D hA hSt)]
    congr 1
    funext Y
    by_cases hY : Y ∈ G
    · obtain ⟨hY', hYp⟩ := (hGG' Y).mp hY
      have hev : (fun q => kpAdeleEval (Sum.inl p) (Y q)) ∈
          Set.univ.pi fun _ => (O (Sum.inl p) : Set (F (Sum.inl p))) :=
        Set.mem_univ_pi.mpr hYp
      have h1 : Φ (Sum.inl p) ((x * xb * kpWeylUnipotentFamily D hA Y) (Sum.inl p)) = 1 :=
        hΦ _ hpS _ (mul_mem (mul_mem (hxS _ hpS) hxbL)
          (kpWeylUnipotentFamily_apply_mem_liftedLevel D hA hp Y hYp))
      have h2 : (((ψ.compAddMonoidHom (kpAdeleSingle (Sum.inl p)))
          (-simpleRootEntrySum (weylInversionMatrix Fin.revPerm
            fun q => kpAdeleEval (Sum.inl p) (Y q))) : Circle) : ℂ) = 1 := by
        show ((ψ (kpAdeleSingle (Sum.inl p) (-simpleRootEntrySum (weylInversionMatrix Fin.revPerm
            fun q => kpAdeleEval (Sum.inl p) (Y q)))) : Circle) : ℂ) = 1
        rw [hψ _ (neg_mem (simpleRootEntrySum_weylInversionMatrix_mem _ _ _ hYp)), Circle.coe_one]
      rw [Set.indicator_of_mem hY, Set.indicator_of_mem hev, Pi.one_apply, mul_one,
        kpJacquetIntegrand_coverMap D hA hOpen hπ σ hσ ψ f x xb hxb Y, hsplit,
        psi_simpleRootEntrySum_eq_mul ψ (Sum.inl p) Y, h1, h2]
      show 1 * P Y * (Ψ Y * 1) = G'.indicator 1 Y * P Y * Ψ Y
      rw [Set.indicator_of_mem hY', Pi.one_apply]
      ring
    · rw [Set.indicator_of_notMem hY]
      by_cases hY' : Y ∈ G'
      · have hev : (fun q => kpAdeleEval (Sum.inl p) (Y q)) ∉
            Set.univ.pi fun _ => (O (Sum.inl p) : Set (F (Sum.inl p))) := fun hev =>
          hY ((hGG' Y).mpr ⟨hY', Set.mem_univ_pi.mp hev⟩)
        rw [Set.indicator_of_notMem hev, mul_zero]
      · show (0 : ℂ) = G'.indicator 1 Y * P Y * Ψ Y * _
        rw [Set.indicator_of_notMem hY', zero_mul, zero_mul, zero_mul]
  have hginv : ∀ (Y : W → Adeles K) (b : W → F (Sum.inl p)),
      g (Y + fun q => kpAdeleSingle (Sum.inl p) (b q)) = g Y := by
    intro Y b
    have hmem : (Y + fun q => kpAdeleSingle (Sum.inl p) (b q)) ∈ G' ↔ Y ∈ G' := by
      rw [hG', hG']
      refine forall₂_congr fun w hw => forall_congr' fun q => ?_
      rw [Pi.add_apply, kpAdeleEval_add_kpAdeleSingle_of_ne _ _ (hS'p w hw)]
    have hP : P (Y + fun q => kpAdeleSingle (Sum.inl p) (b q)) = P Y := by
      refine finprod_congr fun w => finprod_congr fun hw => ?_
      rw [RestrictedProduct.mul_apply, RestrictedProduct.mul_apply,
        kpWeylUnipotentFamily_add_kpAdeleSingle_apply_of_ne D hA Y b hw]
      rfl
    have hZ : ((Y + fun q => kpAdeleSingle (Sum.inl p) (b q)) - fun q =>
        kpAdeleSingle (Sum.inl p)
          (kpAdeleEval (Sum.inl p) ((Y + fun q => kpAdeleSingle (Sum.inl p) (b q)) q))) =
        Y - fun q => kpAdeleSingle (Sum.inl p) (kpAdeleEval (Sum.inl p) (Y q)) := by
      funext q
      simp only [Pi.add_apply, Pi.sub_apply, map_add, kpAdeleEval_kpAdeleSingle_self]
      abel
    have hΨ : Ψ (Y + fun q => kpAdeleSingle (Sum.inl p) (b q)) = Ψ Y :=
      congrArg (fun Z => ((ψ (-simpleRootEntrySum (weylInversionMatrix Fin.revPerm Z)) :
        Circle) : ℂ)) hZ
    show G'.indicator 1 _ * P _ * Ψ _ = G'.indicator 1 Y * P Y * Ψ Y
    rw [hP, hΨ]
    by_cases hY : Y ∈ G'
    · rw [Set.indicator_of_mem hY, Set.indicator_of_mem (hmem.mpr hY)]
      rfl
    · rw [Set.indicator_of_notMem hY, Set.indicator_of_notMem (mt hmem.mp hY)]
  rw [hL, hR, integral_mul_kpAdeleEval_eq p μ hμ μv hμv g hginv h]
  rfl

end Cover

section NumberField

variable {K : Type u} [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)] {n : ℕ} [NeZero n]
  {r : ℕ} (hζ : (primitiveRoots n K).Nonempty) (c : ℤ)
  (hc : ∀ v : NumberFieldPlace K, (typeASteinbergProjection r (placeCompletion K v)).ker ≤
    Subgroup.center (TypeASteinbergGroup r (placeCompletion K v)))
  (ρ : ∀ v : NumberFieldPlace K,
    (typeASteinbergProjection r (placeCompletion K v)).ker →* rootsOfUnity n K)
  {J : ∀ v : NumberFieldPlace K,
    Subgroup (Matrix.SpecialLinearGroup (Fin (r + 1)) (placeCompletion K v))}
  (hJ : ∀ v ∈ kpNumberFieldTamePlaces (K := K) n,
    J v = integralSpecialLinear (r + 1) (kpNumberFieldIntegralRings v))
  (s : ∀ v : NumberFieldPlace K, J v →* (steinbergPushoutCocycle (hc v) (ρ v)).Extension)
  (hs : ∀ v (x : J v), (s v x).right = x.val)
  (hcoeff : ∀ (v : NumberFieldPlace K) (α : TypeARoot (r + 1)) (a b : (placeCompletion K v)ˣ),
    ρ v (typeASteinbergDefect α a b) = (WeilHilbertSymbol.kpNumberFieldPlacePairing hζ v a b)⁻¹)
  (hTor : Function.Injective (typeATorusQuotientProjection r K))

local notation "D₀" => WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs
local notation "σ₀" =>
  WeilHilbertSymbol.kpNumberFieldAdelicRationalLift hζ c hc ρ hJ s hs hcoeff hTor

omit [CompactSpace (AdeleQuotient K)] in
open Classical in
/-- **The splitting of the Jacquet integral at an added place** on the number field cover built
from the Hilbert symbol, for an injective central character `ε` and a covolume-one Haar measure
`μ`: the property `KPThetaWhittakerPlaceSplittingProperties` of this cover. -/
theorem kpThetaWhittakerPlaceSplittingProperties_numberField
    [∀ v, TopologicalSpace ((D₀).localCocycle v).Extension]
    [∀ v, IsTopologicalGroup ((D₀).localCocycle v).Extension]
    (hOpen : ∀ᶠ v in cofinite,
      IsOpen ((D₀).liftedLevel v : Set ((D₀).localCocycle v).Extension))
    (hπ : ∀ v, IsLocalHomeomorph (projection ((D₀).localCocycle v)))
    (ε : rootsOfUnity n K →* ℂˣ) (μ : @Measure (Adeles K) (borel (Adeles K)))
    (hε : Function.Injective ε) (hμ : IsCovolumeOneAdeleHaar μ) :
    KPThetaWhittakerPlaceSplittingProperties D₀ c hOpen hπ
      (fun a => Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property)) σ₀
      (WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ c hc ρ hJ s hs hcoeff hTor)
      ε μ := by
  intro ω hω H hH hcH hB ω' hω' ψ hψc _ _
  have hA : ∀ a : rootsOfUnity n K, a ^ n = 1 :=
    fun a => Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property)
  let := (D₀).adelicTopology
  obtain ⟨xb, hxb⟩ :=
    (D₀).coverMap_surjective (σ₀ (GroupScheme.GeneralLinear.permGL K Fin.revPerm))⁻¹
  have hxbfin : {w | xb w ∉ (D₀).liftedLevel w}.Finite :=
    Filter.eventually_cofinite.mp xb.eventually
  have hψfin := finite_setOf_kpAdeleSingle_ne_one ψ hψc
  have hEfin := kpStarExceptionalPlaces_finite D₀ hH
  refine ⟨(hEfin.union (hψfin.union hxbfin)).toFinset, ?_⟩
  intro S hS v hvS μv hμv f hf hpure η hη u
  have hnot : ∀ w ∉ S, w ∉ kpStarExceptionalPlaces D₀ H ∧
      (∀ x ∈ kpNumberFieldIntegralRings (K := K) w, ψ (kpAdeleSingle w x) = 1) ∧
      xb w ∈ (D₀).liftedLevel w := by
    intro w hw
    have h0 : w ∉ (hEfin.union (hψfin.union hxbfin)).toFinset := fun h => hw (hS h)
    rw [Set.Finite.mem_toFinset] at h0
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_exists, not_and, not_not] at h0
    exact ⟨h0.1, h0.2.1, h0.2.2⟩
  have htame : ∀ w ∉ S, w ∈ kpNumberFieldTamePlaces (K := K) n := fun w hw => by
    by_contra h
    exact (hnot w hw).1 (Or.inl h)
  have hLH : ∀ w ∉ S, (D₀).liftedLevel w ⊓ kpLocalTorusPreimage D₀ w ≤ H w := fun w hw => by
    by_contra h
    exact (hnot w hw).1 (Or.inr h)
  obtain ⟨⟨Φ, hF1, hpureΦ⟩, hlevel⟩ := hpure
  by_cases hne : ∃ x₀ : (D₀).RestrictedLocalCovers, f ((D₀).coverMap x₀) ≠ 0
  swap
  · push Not at hne
    have h0 (e : (D₀).cocycle.Extension) : f e = 0 := by
      obtain ⟨x₀, rfl⟩ := (D₀).coverMap_surjective e
      exact hne x₀
    simp [kpPlaceSetWhittakerIntegral, h0]
  rcases v with p | w
  swap
  · exact (htame _ hvS : False).elim
  obtain ⟨xη, hxηS, rfl⟩ := (mem_kpPlaceSetCover_iff D₀ S η).mp (Subgroup.mem_inf.mp hη).2
  have htorη : ∀ w, xη w ∈ kpLocalTorusPreimage D₀ w :=
    (coverMap_mem_kpAdelicTorusPreimage_iff D₀ xη).mp (Subgroup.mem_inf.mp hη).1
  let U := kpNumberFieldUnipotentLiftFamily D₀ hOpen hπ σ₀ hA
    (WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ c hc ρ hJ s hs hcoeff hTor)
  obtain ⟨_, _, _, htor, hunip⟩ :=
    (mem_borelInducedFunctions (kpNumberFieldAdelicProjection D₀) U _ _ ω' f).mp hf
  have hgen (a : rootsOfUnity n K) (e : (D₀).cocycle.Extension) :
      f (inl (D₀).cocycle a * e) = (ε a : ℂ) * f e := by
    let m : kpPowerCenterPreimage D₀ c :=
      ⟨inl (D₀).cocycle a, inl_mem_kpPowerCenterPreimage D₀ c a⟩
    let mB : borelPreimage (kpNumberFieldAdelicProjection D₀) := ⟨m, hB (hcH m.2)⟩
    have hm : (kpNumberFieldAdelicProjection D₀).subgroupComap _ mB = 1 :=
      Subtype.ext (kpNumberFieldAdelicProjection_inl D₀ a)
    have hmod : borelHalfModulus (kpNumberFieldAdelicProjection D₀) mB = 1 := by
      change (parabolicHalfCharacter K (BlockShape.singletons r)).toMonoidHom
        ((kpNumberFieldAdelicProjection D₀).subgroupComap _ mB) = 1
      rw [hm, map_one]
    change f ((m : (D₀).cocycle.Extension) * e) = _
    rw [htor ⟨m, hcH m.2⟩ e, hω'.2.1 m, hω.2.1 a,
      show borelHalfModulus (kpNumberFieldAdelicProjection D₀) ⟨m, hB (hcH m.2)⟩ = 1 from hmod]
    simp
  have hFv : Φ (Sum.inl p) = kpLocalSphericalVector D₀ hA (Sum.inl p) (H (Sum.inl p))
      (kpLocalSphericalCharacter D₀ H hB ω' (Sum.inl p)) :=
    WeilHilbertSymbol.kpNumberField_eq_kpLocalSphericalVector_of_pureTensor hζ c hc ρ hJ s hs
      hcoeff hA H hH hB ω' ε hε (fun hab => U.lift hab) (fun hab => U.isUnipotentLift hab) f Φ
      (S : Set (NumberFieldPlace K)) S.finite_toSet hF1 hpureΦ hne htor
      (fun hab X e => hunip hab X e) hgen hlevel (Sum.inl p) (htame _ hvS) hvS (hLH _ hvS)
  have hmH : xη (Sum.inl p) ∈ H (Sum.inl p) :=
    hLH _ hvS (Subgroup.mem_inf.mpr ⟨hxηS _ hvS, htorη _⟩)
  have hmem : (D₀).localEmbedding (Sum.inl p) (xη (Sum.inl p)) ∈ kpAdelicLocalProduct D₀ H := by
    refine ⟨RestrictedProduct.mulSingle (D₀).liftedLevel (Sum.inl p) (xη (Sum.inl p)),
      fun w => ?_, rfl⟩
    by_cases hw : w = Sum.inl p
    · subst hw
      rw [RestrictedProduct.mulSingle_eq_same]
      exact hmH
    · rw [RestrictedProduct.mulSingle_eq_of_ne _ _ hw]
      exact (H w).one_mem
  have hlaw := RestrictedProductCocycleData.local_left_law Φ S.finite_toSet hF1 f hpureΦ hne
    (Sum.inl p) (xη (Sum.inl p)) _ (fun e => htor ⟨_, hmem⟩ e)
  have h1 := hlaw 1
  rw [mul_one, hF1 _ hvS _ (hxηS _ hvS), hF1 _ hvS _ (one_mem _), mul_one] at h1
  have hxp : ∀ g, Φ (Sum.inl p) (xη (Sum.inl p) * g) = Φ (Sum.inl p) g := fun g => by
    rw [hlaw g, ← h1, one_mul]
  have hxbright : (xb (Sum.inl p)).right = (GroupScheme.GeneralLinear.permGL
      (placeCompletion K (Sum.inl p)) (Fin.revPerm : Equiv.Perm (Fin r)))⁻¹ := by
    have h := congrArg (fun e : (D₀).cocycle.Extension => e.right (Sum.inl p)) hxb
    simp only [NormalizedTwoCocycle.Extension.inv_right,
      WeilHilbertSymbol.kpNumberFieldAdelicRationalLift_right] at h
    rw [← (D₀).coverMap_right_apply, h, RestrictedProduct.inv_apply, adelicLinearDiagonal_apply,
      GroupScheme.GeneralLinear.map_permGL]
  have hxbL : xb (Sum.inl p) ∈ (D₀).liftedLevel (Sum.inl p) := (hnot _ hvS).2.2
  have hxbp := eq_inv_sectionMap_permGL_of_mem_liftedLevel D₀ (htame _ hvS) _ hxbL hxbright
  have hcore := kpPlaceSetWhittakerIntegral_insert_eq_mul D₀ hA hOpen hπ σ₀
    (WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ c hc ρ hJ s hs hcoeff hTor)
    μ hμ.1 p (htame _ hvS) μv hμv ψ (hnot _ hvS).2.1 htame hvS (fun w => Finset.mem_insert) f Φ
    hF1 hpureΦ xη xb hxb hxbp hxbL hxηS hxp u
  rw [hFv] at hcore
  exact hcore

end NumberField

/-- **The splitting of the Jacquet integral at an added place** (Kazhdan and Patterson,
*Metaplectic forms*, p. 119) on the number field cover built from the Hilbert symbol, with an
injective central character `ε` and a covolume-one Haar measure `μ`. -/
theorem kpThetaWhittakerPlaceSplittingStatement : KPThetaWhittakerPlaceSplittingStatement.{u} := by
  intro K _ _ _ n _ hζ r c hc ρ J hJ s hs hcoeff hTor _ _ hOpen hπ ε μ hε hμ
  exact kpThetaWhittakerPlaceSplittingProperties_numberField hζ c hc ρ hJ s hs hcoeff hTor hOpen hπ
    ε μ hε hμ

end Langlands.KazhdanPatterson
