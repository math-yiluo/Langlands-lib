import Langlands.Representation.RealReductive.FiniteIndexCosetProjection
import Langlands.Representation.RealReductive.InnerTypeEnvelopingCenterProof

/-! # Admissibility and infinitesimal character of finite-index induction -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Langlands.Archimedean Langlands.Algebra Langlands.LinearLieGroup
open scoped Classical Matrix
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
variable {U : Subgroup G} [U.Normal] [Fintype (G ⧸ U)]

/-- A finite-index induced model whose inducing action extends the given action
of the identity component on the same space. -/
def IsFiniteIndexComponentModel (hU : H ≤ U) (σ : HilbertRepresentation.{v,i} H)
    (δ : HilbertRepresentation.{v,w} G) : Prop :=
  ∃ π : U →* (σ.Space →L[ℂ] σ.Space), (∀ x : H, π (Subgroup.inclusion hU x) = σ.action x) ∧
    ∃ e : δ.Space ≃ₗᵢ[ℂ] PiLp 2 (fun _ : G ⧸ U => σ.Space),
      ∀ g x, e (δ.action g x) = finiteIndexInducedAction U π g (e x)

variable {hU : Subgroup.connectedComponentOfOne G ≤ U}
  {σ : HilbertRepresentation.{v,i} (Subgroup.connectedComponentOfOne G)} {δ : HilbertRepresentation.{v,w} G}
set_option maxHeartbeats 1600000 in
/-- A compact intertwiner is determined by its projection onto the identity coset. -/
theorem IsFiniteIndexComponentModel.admissible (hm : IsFiniteIndexComponentModel hU σ δ)
    (hσ : IsAdmissibleLC σ.action (D).maximalCompact) : IsAdmissibleLC δ.action R.maximalCompact := by
  obtain ⟨π,hπ,e,he⟩ := hm
  let q := (finiteIndexInducedIdentityEvaluation U π).val.comp e.toContinuousLinearEquiv.toContinuousLinearMap
  have hq (k : H) (x : δ.Space) : q (δ.action k x) = σ.action k (q x) := by
    change (finiteIndexInducedIdentityEvaluation U π).val (e (δ.action k x)) = _
    rw [he, ← hπ]
    exact (finiteIndexInducedIdentityEvaluation U π).property (Subgroup.inclusion hU k) (e x)
  intro d τ hτ
  let τ' := τ.comp R.identityCompactInclusion
  let S := intertwiners δ.action R.maximalCompact d τ
  let T := intertwiners σ.action (D).maximalCompact d τ'
  have : FiniteDimensional ℂ T := hσ d τ' (hτ.comp R.continuous_identityCompactInclusion)
  let f : S →ₗ[ℂ] T :=
    { toFun := fun a => ⟨q.toLinearMap.comp a.val, fun k x => by
        change q (a.val (τ (R.identityCompactInclusion k) *ᵥ x)) = σ.action k (q (a.val x))
        rw [a.property (R.identityCompactInclusion k) x]
        exact hq k _⟩
      map_add' := fun a b => Subtype.ext (LinearMap.ext (fun x => map_add q (a.val x) (b.val x)))
      map_smul' := fun c a => Subtype.ext (LinearMap.ext (fun x => map_smul q c (a.val x))) }
  change FiniteDimensional ℂ S
  apply FiniteDimensional.of_injective f
  apply (injective_iff_map_eq_zero f).mpr
  intro a ha
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  change a.val x = 0
  apply e.injective
  rw [map_zero, ← finiteIndexInduced_sum_section U π (fun b => (R.compactQuotientSection hU b : G))
    (R.compactQuotientSection_spec hU) (e (a.val x))]
  apply Finset.sum_eq_zero
  intro b _
  let k := (R.compactQuotientSection hU b)⁻¹
  have hz : q (a.val (τ k *ᵥ x)) = 0 := DFunLike.congr_fun (congrArg Subtype.val ha) _
  rw [a.property k x] at hz
  change (finiteIndexInducedIdentityEvaluation U π).val (e (δ.action k (a.val x))) = 0 at hz
  rw [he, show (k : G) = (R.compactQuotientSection hU b : G)⁻¹ from rfl] at hz
  rw [hz, map_zero, map_zero]

end RealReductiveGroup

namespace GKModule
variable {R} {I : Type t} [Group I] [Fintype I] {p : R.maximalCompact →* I} {s : I → R.maximalCompact}
  {X : GKModule.{u,v,w} R} {Y : GKModule.{u,v,i} R.identityComponent}

private theorem center_apply_compact (hR : R.IsInnerType) (z : R.envelopingCenter)
    (k : R.maximalCompact) (x : X.Space) :
    UniversalEnvelopingAlgebra.lift ℂ X.lieAction z.val (X.compactAction k x) =
      X.compactAction k (UniversalEnvelopingAlgebra.lift ℂ X.lieAction z.val x) := by
  have he := lift_apply_map_of_intertwines X.lieAction
    (X.lieAction.comp (R.complexAdjoint (k : G)).toLieHom) (X.compactAction k)
    (X.compatible.2.2.2 k) z.val x
  rw [lift_comp_apply] at he
  have hz : envelopingHom (R.complexAdjoint (k : G)).toLieHom z.val = z.val :=
    innerTypeEnvelopingCenter A G R hR (k : G) z.val z.prop
  rw [hz] at he
  exact he.symm

/-- The exact central action on the identity coset propagates to all its
compact translates in inner type. -/
theorem CosetFiber.hasSpecifiedInfinitesimalCharacter (C : X.CosetFiber Y p s) (hR : R.IsInnerType)
    {χ : (D).envelopingCenter →ₐ[ℂ] ℂ} (hc : HasSpecifiedInfinitesimalCharacter (D) Y.lieAction χ) :
    HasSpecifiedInfinitesimalCharacter R X.lieAction (R.componentCharacterPullback χ) := by
  intro z
  apply LinearMap.ext
  intro x
  have h (y : Y.Space) : UniversalEnvelopingAlgebra.lift ℂ X.lieAction z.val (C.incl y) =
      (R.componentCharacterPullback χ) z • C.incl y := by
    have he := lift_apply_map_of_intertwines (Y.lieAction.comp (E).toLieHom) X.lieAction
      C.incl C.incl_lie z.val y
    rw [lift_comp_apply] at he
    let z' := LieEnvelopingEquiv.center (LieEnvelopingEquiv.enveloping E) z
    change C.incl (UniversalEnvelopingAlgebra.lift ℂ Y.lieAction z'.val y) = _ at he
    rw [hc z'] at he
    exact he.symm.trans (map_smul C.incl (χ z') y)
  change UniversalEnvelopingAlgebra.lift ℂ X.lieAction z.val x = R.componentCharacterPullback χ z • x
  rw [← C.isProjection.2.2.2.2.2 x, cosetSum_apply, map_sum, Finset.smul_sum]
  exact Finset.sum_congr rfl (fun a _ => by rw [center_apply_compact hR, LinearMap.comp_apply, h, map_smul])
end GKModule
end Langlands.RealReductive
