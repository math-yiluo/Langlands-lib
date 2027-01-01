import Langlands.Representation.RealReductive.CayleyStabilizerCount
import Langlands.Representation.RealReductive.Bridge.BasicDataCentralCharacter
import Langlands.Representation.RealReductive.NormalizedInductionCentralCharacterProof

/-! # Counting the stabilizer components modulo the center -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Langlands.Archimedean Langlands.LinearLieGroup
open scoped Classical InnerProductSpace Langlands.RealReductive
namespace Langlands.RealReductive
universe u v w z i k r l
set_option maxHeartbeats 2600000
namespace HilbertRepresentation
variable {G : Type v} [Group G] [TopologicalSpace G] {H U : Subgroup G}
  {π : HilbertRepresentation.{v,w} G} {ρ : HilbertRepresentation.{v,z} H}
  {ι : Type i} {δ : ι → HilbertRepresentation.{v,r} H}
  {κ : Type k} [Fintype κ] {τ : κ → HilbertRepresentation.{v,l} G}
local notation "W" => (H ⊔ Subgroup.center G : Subgroup G)

/-- Adjoining the center to the restricting subgroup preserves an embedded
irreducible whenever the center acts by scalars in the ambient representation. -/
private theorem exists_extension_of_central_scalars
    (hc : ∀ g ∈ Subgroup.center G, ∃ a : ℂ, ∀ x, π.action g x = a • x)
    (hi : ρ.IsIrreducible) (j : ρ.Space →ₗᵢ[ℂ] π.Space)
    (hj : ∀ (h : H) z, j (ρ.action h z) = π.action h (j z)) :
    ∃ (η : HilbertRepresentation.{v,z} (W)) (b : η.Space →ₗᵢ[ℂ] π.Space), η.IsIrreducible ∧
      (∀ (g : (W)) z, b (η.action g z) = π.action g (b z)) ∧ ∀ z, ∃ y, b z = j y := by
  let A (g : (W)) := j.toContinuousLinearMap.adjoint.comp ((π.action g).comp j.toContinuousLinearMap)
  have he (g : (W)) (z : ρ.Space) : j (A g z) = π.action g (j z) := by
    obtain ⟨h,hh,c,hc',e⟩ := Subgroup.mem_sup_of_normal_right.mp g.property
    obtain ⟨a,ha⟩ := hc c hc'
    have h : π.action g (j z) = j (a • ρ.action ⟨h,hh⟩ z) := by
      rw [← e,map_mul,mul_apply_eq_comp,ha,map_smul,map_smul,hj]
    change j (j.toContinuousLinearMap.adjoint (π.action g (j z))) = _
    rw [h]
    exact congrArg j (DFunLike.congr_fun j.adjoint_comp_self _)
  let B : (W) →* (ρ.Space →L[ℂ] ρ.Space) :=
    { toFun := A
      map_one' := by
        ext1 z
        apply j.injective
        rw [he,Subgroup.coe_one,map_one,one_apply_eq_self,one_apply_eq_self]
      map_mul' := fun g h => by
        ext1 z
        apply j.injective
        rw [he,mul_apply_eq_comp,he,he,Subgroup.coe_mul,map_mul,mul_apply_eq_comp] }
  have hB : IsContinuousRepresentation B := by
    let f : (W) × ρ.Space → G × π.Space := fun p => (p.1.val,j p.2)
    have hf : Continuous f := (continuous_subtype_val.comp continuous_fst).prodMk
      (j.continuous.comp continuous_snd)
    exact j.toContinuousLinearMap.adjoint.continuous.comp (π.continuous_action.comp hf)
  refine ⟨⟨ρ.Space,B,hB⟩,j,⟨hi.1,fun S hS hstable => hi.2 S hS ?_⟩,he,fun z => ⟨z,rfl⟩⟩
  intro h z hz
  let g : (W) := ⟨h,Subgroup.mem_sup_left h.property⟩
  have hg : ρ.action h z = A g z := j.injective ((hj h z).trans (he g z).symm)
  rw [hg]
  exact hstable g z hz

theorem HasOrthogonalSubfamily.exists_sup_center (hs : (π.restrict H).HasOrthogonalSubfamily δ)
    (hc : ∀ g ∈ Subgroup.center G, ∃ a : ℂ, ∀ x, π.action g x = a • x) :
    ∃ η : ι → HilbertRepresentation.{v,r} (W), (π.restrict (W)).HasOrthogonalSubfamily η := by
  obtain ⟨j,hj,ho⟩ := hs
  choose η b hi hb hr using fun a => exists_extension_of_central_scalars hc (hj a).1 (j a) (hj a).2
  refine ⟨η,b,fun a => ⟨hi a,hb a⟩,fun a c h x y => ?_⟩
  obtain ⟨s,hs⟩ := hr a x
  obtain ⟨t,ht⟩ := hr c y
  exact (congrArg₂ (fun u v : π.Space => ⟪u,v⟫_ℂ) hs ht).trans (ho a c h s t)

/-- Count translates after adjoining the center to the subgroup. -/
theorem IsOrthogonalSumOf.card_le_mul_relIndex_sup_center [IsTopologicalGroup G] [H.Normal]
    [Finite (G ⧸ H)] [Fintype ι] (ht : π.IsOrthogonalSumOf τ) (hu : π.IsUnitary)
    (hc : ∀ g ∈ Subgroup.center G, ∃ a : ℂ, ∀ x, π.action g x = a • x)
    (hs : ρ.IsOrthogonalSumOf δ) (J : ρ.Space →ₗᵢ[ℂ] π.Space)
    (hJ : ∀ (h : H) z, J (ρ.action h z) = π.action h (J z))
    (hU : (W) ≤ U) (ho : π.HasOrthogonalTranslates U J) :
    Fintype.card ι ≤ Fintype.card κ * (W).relIndex U := by
  let : H.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  let : (W).FiniteIndex := Subgroup.finiteIndex_of_le (show H ≤ (W) from le_sup_left)
  let : U.FiniteIndex := Subgroup.finiteIndex_of_le hU
  let := Fintype.ofFinite (G ⧸ (W))
  let := Fintype.ofFinite (G ⧸ U)
  obtain ⟨η,hη⟩ := (hs.translatedSubfamily hu J hJ ho).exists_sup_center hc
  have h := ht.card_subfamily_le_mul_index hu hη
  have hq : Fintype.card (G ⧸ U) = U.index := by rw [Subgroup.index_eq_card,Nat.card_eq_fintype_card]
  rw [Fintype.card_prod,hq,mul_comm U.index, ← Subgroup.relIndex_mul_index hU, ← mul_assoc] at h
  exact Nat.le_of_mul_le_mul_right h (hq ▸ Fintype.card_pos)
end HilbertRepresentation

namespace ParabolicPair
open RealReductiveGroup
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance] connectedComponentNormal
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {n m : ℕ}
  {P : ParabolicPair R} {σ : HilbertRepresentation.{v,w} P.zeroLeviSubgroup}
local notation "H" => Subgroup.connectedComponentOfOne G
local notation "W" => Subgroup.connectedComponentOfOne G ⊔ Subgroup.center G

/-- The index over the intersection with the identity component enlarged by the center. -/
def centralComponentIndex {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (U : Subgroup G) : ℕ :=
  (Subgroup.connectedComponentOfOne G ⊔ Subgroup.center G).relIndex U

theorem HasGeneratingCorootFamily.le_mul_centralComponentIndex (hf : P.HasGeneratingCorootFamily σ (n+1))
    (hI : R.IsInnerType) (hc : P.IsCuspidal) (hd : P.zeroLevi.IsIrreducibleDiscreteSeries σ)
    (hm : P.HasFineInductionSum σ 0 m) {U : Subgroup G} [U.Normal]
    (hU : (W) ≤ U) (hs : P.HasComponentCartanBound U) : 2 ^ (n+1) ≤ m * centralComponentIndex U := by
  let : Finite (G ⧸ H) := (compactCartanIdentityComponent R).2.2.1
  let : ConnectedSpace H := isConnected_iff_connectedSpace.mp isConnected_connectedComponent
  have hb : P.IsBasicData σ 0 := ⟨hc,.inl hd⟩
  obtain ⟨ω,hω⟩ := hb.exists_centralCharacter
  obtain ⟨χ,hχ⟩ := normalizedInductionCentralCharacter _ _ R P σ 0 ω hω
  obtain ⟨τ,ht,hdτ,F,⟨hQ,hv,hx⟩,_⟩ := hf
  obtain ⟨_,_,⟨_,_,_,_,hδ,_⟩,_⟩ := CorootFamily.hasLimitSumAt.{u,v,w,w} F P.componentPair hQ τ hdτ hv hx
  obtain ⟨J,hJ,ho⟩ := ht.exists_orthogonalTranslates 0 hI hd.1 hb.isUnitary (le_sup_left.trans hU)
    ((P.hasComponentStabilizerBound_iff σ U hI hd).mpr hs)
  obtain ⟨_,_,_,hu,ht',_⟩ := hm
  simpa [centralComponentIndex] using ht'.card_le_mul_relIndex_sup_center hu
    (fun g hg => ⟨(χ ⟨g,hg⟩ : ℂ),hχ ⟨g,hg⟩⟩) hδ J hJ hU ho

end ParabolicPair
end Langlands.RealReductive
