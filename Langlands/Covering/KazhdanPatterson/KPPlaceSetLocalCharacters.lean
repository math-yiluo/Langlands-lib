import Langlands.Covering.KazhdanPatterson.KPLocalSphericalVectors
import Langlands.Covering.KazhdanPatterson.KPPlaceSetSplit
import Langlands.Covering.KazhdanPatterson.AdelicLevelNeighborhoods
import Langlands.Representation.Twist.ContinuousCharacterProof

/-!
# The product formula for the local restrictions of an adelic inducing character

Let `H v` be subgroups of the local covers whose restricted product `H̃_* = kpAdelicLocalProduct D H`
lies over the diagonal torus, and let `ω'` be a continuous character of `H̃_*`. The character
`Ω = ω' δ_B^{1/2}` of `H̃_*` restricts along the local embeddings to the characters
`λ_v = kpLocalSphericalCharacter D H hB ω' v` of `H v`. This module proves that `Ω` is the
restricted product of the `λ_v`: for a family `x` with `x v ∈ H v` at every place, `λ_v (x v) = 1`
for almost all `v`, and `Ω (coverMap x) = ∏_v λ_v (x v)`.

The proof has two steps. First, there is a finite set `T` of places, containing the places that
are not tame, such that `Ω` is trivial on the images of the families in the lifted levels that are
trivial on `T`. For `ω'` this is the absence of small subgroups in `ℂˣ`: by continuity, `ω'` maps
these images, which form a group, into the disc of radius `1/2` around `1`, and the only element
of `ℂˣ` all of whose powers lie in that disc is `1`. For `δ_B^{1/2}` the diagonal entries of the
projection of such an image are ideles that are units at the finite places and `1` at the
infinite places, hence of absolute value `1`. Second, a family is the product of its components at
the finitely many places of `T` and of those where it leaves the lifted level, and of a family to
which the first step applies.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Langlands.Global Langlands.GeneralLinear Langlands.Covering.GenuineAutomorphic
open KTheory NumberField GlobalClassFieldTheory.Reciprocity
open NormalizedTwoCocycle.Extension (projection)
open Filter _root_.Topology
open scoped NNReal RestrictedProduct
open Classical

attribute [local instance] trivialCoefficientAction

universe u w

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ} {A : Type w}
  [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A)

local notation "V" => NumberFieldPlace K
local notation "O" => kpNumberFieldIntegralRings (K := K)
local notation:max "E" v:max => NormalizedTwoCocycle.Extension (D.localCocycle v)
local notation "L" => D.liftedLevel
local notation "p" => kpNumberFieldAdelicProjection D

private theorem kpAdeleEval_diag_coverMap (w : V) (x : D.RestrictedLocalCovers)
    {t : Fin r → Ideles K}
    (ht : p (D.coverMap x) = GroupScheme.GeneralLinear.diagonalMatrixUnits (Adeles K) t)
    (i : Fin r) :
    kpAdeleEval w (t i : Adeles K) = (x w).right.val i i := by
  rw [← kpAdelicGLEval_projection_coverMap, kpAdelicGLEval_apply_val, ht,
    GroupScheme.GeneralLinear.diagonalMatrixUnits_val, Matrix.diagonal_apply_eq]

private theorem coverMap_diag_finite_integral (x : D.RestrictedLocalCovers)
    (hxL : ∀ v ∈ kpNumberFieldTamePlaces n, x v ∈ L v)
    (hx1 : ∀ v ∉ kpNumberFieldTamePlaces n, x v = 1) {t : Fin r → Ideles K}
    (ht : p (D.coverMap x) = GroupScheme.GeneralLinear.diagonalMatrixUnits (Adeles K) t)
    (i : Fin r) (w : Langlands.Global.FinitePlace K) :
    (t i).val.2 w ∈ w.adicCompletionIntegers K := by
  have he := kpAdeleEval_diag_coverMap D (.inl w) x ht i
  change (finitePlaceCompletionRingEquiv w).symm ((t i).val.2 w) = _ at he
  have hi : (finitePlaceCompletionRingEquiv w).symm ((t i).val.2 w) ∈ O (.inl w) := by
    rw [he]
    by_cases hw : (Sum.inl w : V) ∈ kpNumberFieldTamePlaces n
    · have h := ((D.mem_liftedLevel_iff _ _).mp (hxL _ hw)).2
      rw [adelicTameLinearLevel, ite_eq_left hw, GeneralLinearGroup.mem_integralSubgroup] at h
      exact h.1 i i
    · rw [hx1 _ hw, NormalizedTwoCocycle.Extension.one_right, Units.val_one, Matrix.one_apply_eq]
      exact (O (.inl w)).one_mem
  have h := ((finitePlaceCompletionRingEquiv_mem_integers_iff w _).trans
    ((finitePlaceCompletion_mem_integers_iff_norm_le_one (HeightOneSpectrum.adicAbv K w)
      (HeightOneSpectrum.isNonarchimedean_adicAbv K w) _).trans
      (mem_kpNumberFieldIntegralRings_iff_norm w _).symm)).mpr hi
  rwa [RingEquiv.apply_symm_apply] at h

/-- The Borel half modulus is one on the image of a family that lies in the lifted level at the
tame places and is trivial at the other places, provided the image lies over the diagonal
torus. -/
theorem borelHalfModulus_coverMap_eq_one (x : D.RestrictedLocalCovers)
    (hxL : ∀ v ∈ kpNumberFieldTamePlaces n, x v ∈ L v)
    (hx1 : ∀ v ∉ kpNumberFieldTamePlaces n, x v = 1)
    (ht : D.coverMap x ∈ kpAdelicTorusPreimage D) :
    (borelHalfModulus p ⟨D.coverMap x, kpAdelicTorusPreimage_le_borelPreimage D ht⟩ : ℂ) = 1 := by
  obtain ⟨t, hpt⟩ := mem_borelTorusPreimage_iff.mp ht
  have hptInv : p (D.coverMap x⁻¹) =
      GroupScheme.GeneralLinear.diagonalMatrixUnits (Adeles K) t⁻¹ := by
    rw [map_inv, map_inv, hpt, map_inv]
  have hxL' : ∀ v ∈ kpNumberFieldTamePlaces n, x⁻¹ v ∈ L v := fun v hv => by
    rw [RestrictedProduct.inv_apply]
    exact inv_mem (hxL v hv)
  have hx1' : ∀ v ∉ kpNumberFieldTamePlaces n, x⁻¹ v = 1 := fun v hv => by
    rw [RestrictedProduct.inv_apply, hx1 v hv, inv_one]
  have hfin (i : Fin r) : (ideleProductEquiv K (t i)).2 ∈ IdeleAbsoluteValue.allIntegral K :=
    ⟨fun w => coverMap_diag_finite_integral D x hxL hx1 hpt i w,
      fun w => coverMap_diag_finite_integral D x⁻¹ hxL' hx1' hptInv i w⟩
  have hinf (i : Fin r) (w : Langlands.Global.InfinitePlace K) : (t i).val.1 w = 1 := by
    have he := kpAdeleEval_diag_coverMap D (.inr w) x hpt i
    change (t i).val.1 w = _ at he
    rw [hx1 (.inr w) (fun h => h), NormalizedTwoCocycle.Extension.one_right, Units.val_one,
      Matrix.one_apply_eq] at he
    exact he
  have habs (i : Fin r) : ((IdeleAbsoluteValue.full K (t i) : ℝ≥0) : ℝ) = 1 := by
    rw [IdeleAbsoluteValue.coe_full]
    have hnorm (w : Langlands.Global.FinitePlace K) : ‖(t i).val.2 w‖ = 1 :=
      IdeleAbsoluteValue.norm_eq_one_of_mem_allIntegral K _ (hfin i) w
    simp only [hinf, norm_one, one_pow, Finset.prod_const_one, hnorm, finprod_one, one_mul]
  rw [borelHalfModulus_of_map_eq_diagonal _ hpt]
  simp [habs]

section Characters

variable (H : ∀ v, Subgroup (D.localCocycle v).Extension)
  (hB : kpAdelicLocalProduct D H ≤ borelPreimage (kpNumberFieldAdelicProjection D))
  (ω' : kpAdelicLocalProduct D H →* ℂˣ)

omit [NeZero n] in
/-- The image of a family with components in the subgroups `H v` lies in their restricted
product. -/
theorem coverMap_mem_kpAdelicLocalProduct {x : D.RestrictedLocalCovers} (hx : ∀ v, x v ∈ H v) :
    D.coverMap x ∈ kpAdelicLocalProduct D H :=
  ⟨x, hx, rfl⟩

/-- The adelic inducing character `ω' δ_B^{1/2}` on the restricted product of the subgroups
`H v`, whose local restrictions are the characters `kpLocalSphericalCharacter D H hB ω' v`. -/
def kpAdelicSphericalCharacter : kpAdelicLocalProduct D H →* ℂˣ :=
  ω' * (borelHalfModulus p).comp (Subgroup.inclusion hB)

theorem coe_kpAdelicSphericalCharacter (h : kpAdelicLocalProduct D H) :
    (kpAdelicSphericalCharacter D H hB ω' h : ℂ) =
      (ω' h : ℂ) * (borelHalfModulus p ⟨h, hB h.property⟩ : ℂ) :=
  rfl

/-- The local character at `v` is the restriction of the adelic inducing character along the
local embedding. -/
theorem kpLocalSphericalCharacter_eq_comp (v : V) :
    kpLocalSphericalCharacter D H hB ω' v =
      (kpAdelicSphericalCharacter D H hB ω').comp (kpLocalSubgroupEmbedding D H v) :=
  rfl

omit [NeZero n] in
private theorem mulSingle_mem_of_mem {M : ∀ v, Subgroup (E v)} (v : V) {m : E v} (hm : m ∈ M v)
    (w : V) : RestrictedProduct.mulSingle L v m w ∈ M w := by
  by_cases hw : w = v
  · subst w
    rwa [RestrictedProduct.mulSingle_eq_same]
  · rw [RestrictedProduct.mulSingle_eq_of_ne _ _ hw]
    exact (M w).one_mem

omit [NeZero n] in
/-- A continuous character of the restricted product of the subgroups `H v` is trivial on the
images of the families in `L v ⊓ H v` that are trivial on some fixed finite set of places. -/
theorem exists_finset_coverMap_eq_one_of_continuous [∀ v, TopologicalSpace (E v)]
    (hω : letI := D.adelicTopology; Continuous ω') :
    ∃ T : Finset V, ∀ (x : D.RestrictedLocalCovers) (hx : ∀ v, x v ∈ H v),
      (∀ v, x v ∈ L v) → (∀ v ∈ T, x v = 1) →
        ω' ⟨D.coverMap x, coverMap_mem_kpAdelicLocalProduct D H hx⟩ = 1 := by
  let := D.adelicTopology
  let W : Set ℂˣ := {z | ‖(z : ℂ) - 1‖ < 1 / 2}
  have hW : W ∈ 𝓝 (1 : ℂˣ) := by
    refine IsOpen.mem_nhds ?_ (by simp [W])
    exact isOpen_lt (continuous_norm.comp (Units.continuous_val.sub continuous_const))
      continuous_const
  have hpre : ω' ⁻¹' W ∈ 𝓝 (1 : kpAdelicLocalProduct D H) :=
    hω.continuousAt.preimage_mem_nhds (by rwa [map_one])
  obtain ⟨U, hU, hUW⟩ := (mem_nhds_subtype _ _ _).mp hpre
  obtain ⟨T, hT⟩ := D.exists_finset_coverMap_mem_of_mem_nhds_one hU
  refine ⟨T, fun x hx hxL h1 => ?_⟩
  apply Units.ext
  apply complex_eq_one_of_forall_norm_pow_sub_one_lt
  intro k
  have hk : (⟨D.coverMap x, coverMap_mem_kpAdelicLocalProduct D H hx⟩ :
      kpAdelicLocalProduct D H) ^ k ∈ ω' ⁻¹' W := by
    apply hUW
    change D.coverMap x ^ k ∈ U
    rw [← map_pow]
    refine hT _ (fun v => ?_) fun v hv => ?_
    · rw [RestrictedProduct.pow_apply]
      exact pow_mem (hxL v) k
    · rw [RestrictedProduct.pow_apply, h1 v hv, one_pow]
  simp only [Set.mem_preimage, map_pow, W, Set.mem_ofPred_eq, Units.val_pow_eq_pow_val] at hk
  exact hk

/-- There is a finite set `T` of places, containing every place that is not tame, such that the
adelic inducing character is trivial on the images of the families with components in
`L v ⊓ H v` that are trivial on `T`. -/
theorem exists_finset_kpAdelicSphericalCharacter_coverMap_eq_one
    [∀ v, TopologicalSpace (E v)]
    (hT : kpAdelicLocalProduct D H ≤ kpAdelicTorusPreimage D)
    (hω : letI := D.adelicTopology; Continuous ω') :
    ∃ T : Finset V, (∀ v ∉ T, v ∈ kpNumberFieldTamePlaces n) ∧
      ∀ (x : D.RestrictedLocalCovers) (hx : ∀ v, x v ∈ H v),
        (∀ v, x v ∈ L v) → (∀ v ∈ T, x v = 1) →
          kpAdelicSphericalCharacter D H hB ω'
            ⟨D.coverMap x, coverMap_mem_kpAdelicLocalProduct D H hx⟩ = 1 := by
  obtain ⟨T₁, hT₁⟩ := exists_finset_coverMap_eq_one_of_continuous D H ω' hω
  have hfin : {v : V | v ∉ kpNumberFieldTamePlaces n}.Finite :=
    eventually_cofinite.mp (eventually_kpNumberFieldTamePlaces n)
  refine ⟨T₁ ∪ hfin.toFinset, fun v hv => ?_, fun x hx hxL h1 => ?_⟩
  · by_contra h
    exact hv (Finset.mem_union_right _ (hfin.mem_toFinset.mpr h))
  · apply Units.ext
    rw [coe_kpAdelicSphericalCharacter,
      hT₁ x hx hxL fun v hv => h1 v (Finset.mem_union_left _ hv), Units.val_one, one_mul]
    exact borelHalfModulus_coverMap_eq_one D x (fun v _ => hxL v)
      (fun v hv => h1 v (Finset.mem_union_right _ (hfin.mem_toFinset.mpr hv)))
      (hT (coverMap_mem_kpAdelicLocalProduct D H hx))

private theorem kpAdelicSphericalCharacter_coverMap_eq_prod (T : Finset V)
    (hT : ∀ (x : D.RestrictedLocalCovers) (hx : ∀ v, x v ∈ H v),
      (∀ v, x v ∈ L v) → (∀ v ∈ T, x v = 1) →
        kpAdelicSphericalCharacter D H hB ω'
          ⟨D.coverMap x, coverMap_mem_kpAdelicLocalProduct D H hx⟩ = 1)
    (S : Finset V) :
    ∀ (x : D.RestrictedLocalCovers) (hx : ∀ v, x v ∈ H v),
      (∀ v ∉ S, x v ∈ L v ∧ (v ∈ T → x v = 1)) →
        kpAdelicSphericalCharacter D H hB ω'
            ⟨D.coverMap x, coverMap_mem_kpAdelicLocalProduct D H hx⟩ =
          ∏ v ∈ S, kpLocalSphericalCharacter D H hB ω' v ⟨x v, hx v⟩ := by
  induction S using Finset.induction_on with
  | empty =>
    intro x hx hS
    rw [Finset.prod_empty]
    exact hT x hx (fun v => (hS v (Finset.notMem_empty v)).1)
      fun v hv => (hS v (Finset.notMem_empty v)).2 hv
  | insert a S ha ih =>
    intro x hx hS
    set y : D.RestrictedLocalCovers := (RestrictedProduct.mulSingle L a (x a))⁻¹ * x with hy
    have hya : y a = 1 := by
      rw [hy, RestrictedProduct.mul_apply, RestrictedProduct.inv_apply,
        RestrictedProduct.mulSingle_eq_same, inv_mul_cancel]
    have hyne : ∀ v, v ≠ a → y v = x v := by
      intro v hv
      rw [hy, RestrictedProduct.mul_apply, RestrictedProduct.inv_apply,
        RestrictedProduct.mulSingle_eq_of_ne _ _ hv, inv_one, one_mul]
    have hyH : ∀ v, y v ∈ H v := by
      intro v
      by_cases hv : v = a
      · subst hv
        rw [hya]
        exact (H v).one_mem
      · rw [hyne v hv]
        exact hx v
    have hyS : ∀ v ∉ S, y v ∈ L v ∧ (v ∈ T → y v = 1) := by
      intro v hv
      by_cases hva : v = a
      · subst hva
        rw [hya]
        exact ⟨(L v).one_mem, fun _ => rfl⟩
      · rw [hyne v hva]
        exact hS v (by simp [hva, hv])
    have hloc : D.localEmbedding a (x a) = D.coverMap (RestrictedProduct.mulSingle L a (x a)) :=
      rfl
    have hxy : D.coverMap x = D.localEmbedding a (x a) * D.coverMap y := by
      rw [hloc, hy, map_mul, map_inv, mul_inv_cancel_left]
    have hsub : (⟨D.coverMap x, coverMap_mem_kpAdelicLocalProduct D H hx⟩ :
        kpAdelicLocalProduct D H) = kpLocalSubgroupEmbedding D H a ⟨x a, hx a⟩ *
          ⟨D.coverMap y, coverMap_mem_kpAdelicLocalProduct D H hyH⟩ :=
      Subtype.ext hxy
    rw [hsub, map_mul, ih y hyH hyS, Finset.prod_insert ha]
    congr 1
    refine Finset.prod_congr rfl fun v hv => ?_
    have hva : v ≠ a := fun h => ha (h ▸ hv)
    rw [show (⟨y v, hyH v⟩ : H v) = ⟨x v, hx v⟩ from Subtype.ext (hyne v hva)]

/-- **Product formula.** For a family `x` with `x v ∈ H v` at every place, the local characters
`λ_v = kpLocalSphericalCharacter D H hB ω' v` satisfy `λ_v (x v) = 1` for almost all `v`, and the
adelic inducing character `ω' δ_B^{1/2}` at the image of `x` is `∏_v λ_v (x v)`. Here `H̃_*` lies
over the diagonal torus and `ω'` is continuous for the adelic topology. -/
theorem kpLocalSphericalCharacter_productFormula [∀ v, TopologicalSpace (E v)]
    (hT : kpAdelicLocalProduct D H ≤ kpAdelicTorusPreimage D)
    (hω : letI := D.adelicTopology; Continuous ω')
    (x : D.RestrictedLocalCovers) (hx : ∀ v, x v ∈ H v) :
    (Function.mulSupport fun v => (kpLocalSphericalCharacter D H hB ω' v ⟨x v, hx v⟩ : ℂ)).Finite ∧
      ∏ᶠ v, (kpLocalSphericalCharacter D H hB ω' v ⟨x v, hx v⟩ : ℂ) =
        kpAdelicSphericalCharacter D H hB ω'
          ⟨D.coverMap x, coverMap_mem_kpAdelicLocalProduct D H hx⟩ := by
  obtain ⟨T, -, hT1⟩ := exists_finset_kpAdelicSphericalCharacter_coverMap_eq_one D H hB ω' hT hω
  have hfin : {v : V | x v ∉ L v}.Finite := x.eventually
  set S := T ∪ hfin.toFinset with hSdef
  have hS : ∀ v ∉ S, x v ∈ L v ∧ (v ∈ T → x v = 1) := by
    intro v hv
    simp only [hSdef, Finset.mem_union, not_or, Set.Finite.mem_toFinset, Set.mem_ofPred_eq,
      not_not] at hv
    exact ⟨hv.2, fun h => absurd h hv.1⟩
  have hone : ∀ v ∉ S, kpLocalSphericalCharacter D H hB ω' v ⟨x v, hx v⟩ = 1 := by
    intro v hv
    have hvT : v ∉ T := fun h => hv (Finset.mem_union_left _ h)
    exact hT1 (RestrictedProduct.mulSingle L v (x v)) (mulSingle_mem_of_mem D v (hx v))
      (mulSingle_mem_of_mem D v (hS v hv).1)
      fun w hw => RestrictedProduct.mulSingle_eq_of_ne _ _ fun h => hvT (h ▸ hw)
  have hsupp : (Function.mulSupport fun v =>
      (kpLocalSphericalCharacter D H hB ω' v ⟨x v, hx v⟩ : ℂ)) ⊆ S := by
    intro v hv
    by_contra h
    apply hv
    change ((kpLocalSphericalCharacter D H hB ω' v ⟨x v, hx v⟩ : ℂˣ) : ℂ) = 1
    rw [hone v h, Units.val_one]
  refine ⟨S.finite_toSet.subset hsupp, ?_⟩
  rw [finprod_eq_prod_of_mulSupport_subset _ hsupp,
    kpAdelicSphericalCharacter_coverMap_eq_prod D H hB ω' T hT1 S x hx hS, Units.coe_prod]

/-- There is a finite set `T` of places, containing every place that is not tame, such that at
every place `v ∉ T` the local character `λ_v` is trivial on `L_v ∩ H v`. -/
theorem exists_finset_kpLocalSphericalCharacter_eq_one [∀ v, TopologicalSpace (E v)]
    (hT : kpAdelicLocalProduct D H ≤ kpAdelicTorusPreimage D)
    (hω : letI := D.adelicTopology; Continuous ω') :
    ∃ T : Finset V, (∀ v ∉ T, v ∈ kpNumberFieldTamePlaces n) ∧
      ∀ v ∉ T, ∀ m : H v, (m : E v) ∈ L v → kpLocalSphericalCharacter D H hB ω' v m = 1 := by
  obtain ⟨T, hTt, hT1⟩ := exists_finset_kpAdelicSphericalCharacter_coverMap_eq_one D H hB ω' hT hω
  refine ⟨T, hTt, fun v hv m hm => ?_⟩
  exact hT1 (RestrictedProduct.mulSingle L v (m : E v)) (mulSingle_mem_of_mem D v m.2)
    (mulSingle_mem_of_mem D v hm)
    fun w hw => RestrictedProduct.mulSingle_eq_of_ne _ _ fun h => hv (h ▸ hw)

end Characters

end Langlands.KazhdanPatterson
