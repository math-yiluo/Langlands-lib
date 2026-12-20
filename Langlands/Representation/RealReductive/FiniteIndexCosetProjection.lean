import Langlands.Representation.RealReductive.ComponentInfinitesimalCharacter
import Langlands.Representation.RealReductive.CosetProjectionTranslation
import Langlands.Representation.RealReductive.FiniteIndexInducedTrace
import Langlands.Representation.RealReductive.HilbertSubquotient
import Langlands.Representation.RealReductive.CompactCartanIdentityComponentProof

/-! # The identity coset in the Harish-Chandra module of finite-index induction -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Langlands.Archimedean Langlands.Algebra Langlands.LinearLieGroup
open scoped Classical TensorProduct
namespace Langlands.RealReductive
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
universe u v w i t
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)
local notation "H" => Subgroup.connectedComponentOfOne G
local notation "D" => R.identityComponent
local notation "E" => LieEnvelopingEquiv.complex R.lieEquivToIdentityComponent

namespace RealReductiveGroup

/-- The component quotient modulo a specified normal subgroup, restricted to the maximal compact. -/
def compactQuotientMap (U : Subgroup G) [U.Normal] : R.maximalCompact →* G ⧸ U :=
  (QuotientGroup.mk' U).comp R.maximalCompact.subtype

theorem compactQuotientMap_surjective {U : Subgroup G} [U.Normal] (hU : H ≤ U) :
    Function.Surjective (R.compactQuotientMap U) := by
  intro a
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective a
  obtain ⟨k, hk⟩ := (compactCartanIdentityComponent R).2.1 (g : G ⧸ H)
  exact ⟨k, QuotientGroup.eq.mpr (hU (QuotientGroup.eq.mp hk))⟩

/-- Compact representatives usable for any model with this subgroup. -/
def compactQuotientSection {U : Subgroup G} [U.Normal] (hU : H ≤ U) : G ⧸ U → R.maximalCompact :=
  Function.surjInv (R.compactQuotientMap_surjective hU)

theorem compactQuotientSection_spec {U : Subgroup G} [U.Normal] (hU : H ≤ U) :
    Function.RightInverse (R.compactQuotientSection hU) (R.compactQuotientMap U) :=
  Function.rightInverse_surjInv _

variable {σ : HilbertRepresentation.{v,i} (Subgroup.connectedComponentOfOne G)}
  {δ : HilbertRepresentation.{v,w} G}
  (q : δ.Space →L[ℂ] σ.Space)
  (hq : ∀ (g : Subgroup.connectedComponentOfOne G) x, q (δ.action g x) = σ.action g (q x))
  (ha : IsAdmissibleLC σ.action R.identityComponent.maximalCompact)
local notation "V" => harishChandraSpace (D) σ.toFrechet
local notation "W" => harishChandraSpace R δ.toFrechet
local notation "dσ" => harishChandraLieAction (D) σ.toFrechet
local notation "dδ" => harishChandraLieAction R δ.toFrechet

/-- A continuous map to a component representation descends to compact-finite
vectors if it intertwines the action of the identity component. -/
def toComponentHarishChandraMap (q : δ.Space →L[ℂ] σ.Space)
    (hq : ∀ (g : Subgroup.connectedComponentOfOne G) x, q (δ.action g x) = σ.action g (q x))
    (ha : IsAdmissibleLC σ.action R.identityComponent.maximalCompact) : W →ₗ[ℂ] V :=
  (q.toLinearMap.comp (W).subtype).codRestrict V (fun x => by
    have hx : x.val ∈ kFiniteVectors δ.toFrechet.linearRepresentation R.maximalCompact := x.property.1
    rw [harishChandraSpace_eq_kFiniteVectors (D) σ.toFrechet ha, mem_kFiniteVectors_iff]
    rw [mem_kFiniteVectors_iff] at hx
    let T := Submodule.span ℂ (Set.range (fun k : R.maximalCompact => δ.action k x.val))
    let : FiniteDimensional ℂ T := hx
    refine Submodule.finiteDimensional_of_le (S₂ := T.map q.toLinearMap) (Submodule.span_le.mpr ?_)
    rintro _ ⟨k,rfl⟩
    exact ⟨δ.action (R.identityCompactInclusion k) x.val,
      Submodule.subset_span ⟨R.identityCompactInclusion k,rfl⟩, hq k x.val⟩)

include hq ha in
theorem toComponentHarishChandraMap_lie (X : R.complexLieAlgebra) (x : W) :
    R.toComponentHarishChandraMap q hq ha (dδ X x) =
      dσ (E X) (R.toComponentHarishChandraMap q hq ha x) := by
  have hreal (Y : R.lieAlgebra) : R.toComponentHarishChandraMap q hq ha
      (dδ ((1 : ℂ) ⊗ₜ[ℝ] Y) x) = dσ ((1 : ℂ) ⊗ₜ[ℝ] R.lieEquivToIdentityComponent Y)
        (R.toComponentHarishChandraMap q hq ha x) := by
    apply Subtype.ext
    symm
    refine ((isHarishChandraModuleOf_harishChandra (D) σ.toFrechet).2.1
      (R.lieEquivToIdentityComponent Y) _).trans ?_
    apply HasLieDerivativeFrechet.lieDerivativeFrechet_eq
    have hx := hasLieDerivativeFrechet_dπ (isHarishChandraModuleOf_harishChandra R δ.toFrechet) Y x
    refine ((q.continuous.tendsto _).comp hx).congr fun r => ?_
    change q (r⁻¹ • (δ.action (R.exp (r • Y)) x.val - (show δ.Space from x.val))) =
      r⁻¹ • (σ.action ((D).exp (r • R.lieEquivToIdentityComponent Y)) (q x.val) - q x.val)
    rw [ContinuousLinearMap.map_smul_of_tower, map_sub, ← hq, ← map_smul,
      R.coe_exp_lieEquivToIdentityComponent]
  induction X using TensorProduct.inductionOn with
  | tmul a Y =>
    have he : (a ⊗ₜ[ℝ] Y : R.complexLieAlgebra) = a • ((1 : ℂ) ⊗ₜ[ℝ] Y) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    simp only [he, map_smul, LieEnvelopingEquiv.complex_tmul, LinearMap.smul_apply, hreal]
  | add X Y hX hY => simp only [map_add, LinearMap.add_apply, hX, hY]

end RealReductiveGroup

variable {R} {I : Type t} [Group I] [Fintype I]

/-- Identify the image of a coset projection with a module for the identity component. -/
structure GKModule.CosetFiber (X : GKModule.{u,v,w} R) (Y : GKModule.{u,v,i} R.identityComponent)
    (p : R.maximalCompact →* I) (s : I → R.maximalCompact) where
  incl : Y.Space →ₗ[ℂ] X.Space
  proj : X.Space →ₗ[ℂ] Y.Space
  left_inv : ∀ x, proj (incl x) = x
  incl_lie : ∀ Z x, incl (Y.lieAction (E Z) x) = X.lieAction Z (incl x)
  proj_lie : ∀ Z x, proj (X.lieAction Z x) = Y.lieAction (E Z) (proj x)
  incl_compact : ∀ k x, incl (Y.compactAction k x) = X.compactAction (R.identityCompactInclusion k) (incl x)
  proj_compact : ∀ k x, proj (X.compactAction (R.identityCompactInclusion k) x) = Y.compactAction k (proj x)
  isProjection : X.IsCosetProjection p s (incl.comp proj)

section Induced
variable {B : Type i} [NormedAddCommGroup B] [InnerProductSpace ℂ B]
  (U : Subgroup G) [U.Normal] [Fintype (G ⧸ U)] (π : U →* (B →L[ℂ] B))
local notation "J" => finiteIndexInducedIdentityInclusion U π
local notation "Q" => Subtype.val (finiteIndexInducedIdentityEvaluation U π)
local notation "ρ" => finiteIndexInducedAction U π
local notation "T" => ContinuousLinearMap.comp J Q
local notation "hT" => finiteIndexInducedIdentityProjection_commute U π

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem finiteIndexInducedIdentityEvaluation_vanish (g : G) (hg : QuotientGroup.mk' U g ≠ 1)
    (x : B) : Q (ρ g (J x)) = 0 := by
  change π (finiteIndexIdentityRepresentative U)⁻¹ (ρ g (J x) (1 : G ⧸ U)) = 0
  rw [finiteIndexInducedAction_apply, one_mul, finiteIndexInducedIdentityInclusion_apply,
    ite_eq_right hg, map_zero, map_zero]

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem finiteIndexInduced_sum_section (s : G ⧸ U → G) (hs : ∀ a, QuotientGroup.mk (s a) = a)
    (x : PiLp 2 (fun _ : G ⧸ U => B)) :
    ∑ a, ρ (s a) (J (Q (ρ (s a)⁻¹ x))) = x := by
  have h := finiteIndexInduced_sum_identityProjection U π
  rw [finiteIndexConjugateSum, finsum_eq_sum_of_fintype] at h
  have hx := DFunLike.congr_fun h x
  simp only [sum_apply, ContinuousLinearMap.id_apply] at hx
  refine Eq.trans (Finset.sum_congr rfl (fun a _ => ?_)) hx
  rw [show quotientConjugate ρ U T hT a = ρ (s a) * T * ρ (s a)⁻¹ from
    (congrArg (quotientConjugate ρ U T hT) (hs a).symm).trans
      (quotientConjugate_mk ρ U T hT (s a))]
  rfl
end Induced

namespace RealReductiveGroup

variable (R)
set_option maxHeartbeats 1800000 in
/-- A finite-index induction model identifies the coefficient module with the
identity coset. Compression to this coset recovers the extending action on
compact elements of the inducing subgroup. -/
theorem exists_cosetFiber_finiteIndex {U : Subgroup G} [U.Normal] [Fintype (G ⧸ U)] (hU : H ≤ U)
    (σ : HilbertRepresentation.{v,i} H) (δ : HilbertRepresentation.{v,w} G)
    (hσ : IsAdmissibleLC σ.action (D).maximalCompact) (hδ : IsAdmissibleLC δ.action R.maximalCompact)
    (π : U →* (σ.Space →L[ℂ] σ.Space)) (hπ : ∀ x : H, π (Subgroup.inclusion hU x) = σ.action x)
    (e : δ.Space ≃ₗᵢ[ℂ] PiLp 2 (fun _ : G ⧸ U => σ.Space))
    (he : ∀ (g : G) x, e (δ.action g x) = finiteIndexInducedAction U π g (e x)) :
    ∃ C : (hilbertGKModule R δ).CosetFiber (hilbertGKModule (D) σ)
        (R.compactQuotientMap U) (R.compactQuotientSection hU),
      ∀ (k : R.maximalCompact) (hk : (k : G) ∈ U) x,
        (C.proj ((hilbertGKModule R δ).compactAction k (C.incl x))).val = π ⟨k,hk⟩ x.val := by
  let j := e.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (finiteIndexInducedIdentityInclusion U π)
  let q := (finiteIndexInducedIdentityEvaluation U π).val.comp e.toContinuousLinearEquiv.toContinuousLinearMap
  have ej (x : σ.Space) : e (j x) = finiteIndexInducedIdentityInclusion U π x := e.apply_symm_apply _
  have eq (x : δ.Space) : q x = (finiteIndexInducedIdentityEvaluation U π).val (e x) := rfl
  have hqj (x : σ.Space) : q (j x) = x := by
    rw [eq, ej, finiteIndexInducedIdentityEvaluation_inclusion]
  have hjU (k : U) (x : σ.Space) : j (π k x) = δ.action k (j x) := by
    apply e.injective
    rw [he, ej, ej, finiteIndexInducedIdentityInclusion_intertwines]
  have hqU (k : U) (x : δ.Space) : q (δ.action k x) = π k (q x) := by
    rw [eq, he]
    exact (finiteIndexInducedIdentityEvaluation U π).property k (e x)
  have hj (k : H) (x : σ.Space) : j (σ.action k x) = δ.action k (j x) := by
    rw [← hπ]; exact hjU _ _
  have hq (k : H) (x : δ.Space) : q (δ.action k x) = σ.action k (q x) := by
    rw [← hπ]; exact hqU (Subgroup.inclusion hU k) _
  let X := hilbertGKModule R δ
  let Y := hilbertGKModule (D) σ
  let f : Y.Space →ₗ[ℂ] X.Space := R.componentHarishChandraMap j hj hδ
  let g : X.Space →ₗ[ℂ] Y.Space := R.toComponentHarishChandraMap q hq hσ
  have hgf (x : Y.Space) : g (f x) = x := Subtype.ext (hqj x.val)
  have hf (Z : R.complexLieAlgebra) (x : Y.Space) : f (Y.lieAction (E Z) x) = X.lieAction Z (f x) :=
    R.componentHarishChandraMap_lie j hj hδ Z x
  have hg (Z : R.complexLieAlgebra) (x : X.Space) : g (X.lieAction Z x) = Y.lieAction (E Z) (g x) :=
    R.toComponentHarishChandraMap_lie q hq hσ Z x
  let s := R.compactQuotientSection hU
  have hs : Function.RightInverse s (R.compactQuotientMap U) := R.compactQuotientSection_spec hU
  have hP : X.IsCosetProjection (R.compactQuotientMap U) s (f.comp g) := by
    refine ⟨hs, ?_, ?_, ?_, ?_, ?_⟩
    · intro x
      simp only [LinearMap.comp_apply, hgf]
    · intro k hk x
      let a : U := ⟨k, (QuotientGroup.eq_one_iff _).mp hk⟩
      exact Subtype.ext ((congrArg j (hqU a x.val)).trans (hjU a (q x.val)))
    · intro Z x
      simp only [LinearMap.comp_apply, hg, hf]
    · intro k hk x
      apply Subtype.ext
      change j (q (δ.action k (j (q x.val)))) = 0
      rw [eq, he, ej, finiteIndexInducedIdentityEvaluation_vanish U π k hk, map_zero]
    · intro x
      rw [GKModule.cosetSum_apply]
      apply Subtype.ext
      apply e.injective
      change e ((harishChandraSpace R δ.toFrechet).subtype (∑ a,
        X.compactAction (s a) ((f.comp g) (X.compactAction (s a)⁻¹ x)))) = e x.val
      rw [map_sum, map_sum]
      refine Eq.trans (Finset.sum_congr rfl (fun a _ => ?_))
        (finiteIndexInduced_sum_section U π (fun a => (s a : G)) hs (e x.val))
      change e (δ.action (s a) (j (q (δ.action (s a : G)⁻¹ x.val)))) = _
      rw [he, ej, eq, he]
  refine ⟨⟨f, g, hgf, hf, hg, fun k x => Subtype.ext (hj k x.val),
    fun k x => Subtype.ext (hq k x.val), hP⟩, ?_⟩
  intro k hk x
  exact (hqU ⟨k,hk⟩ (j x.val)).trans (congrArg (π ⟨k,hk⟩) (hqj x.val))

end RealReductiveGroup
end Langlands.RealReductive
