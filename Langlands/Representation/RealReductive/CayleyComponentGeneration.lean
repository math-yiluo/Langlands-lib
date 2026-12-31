import Langlands.Representation.RealReductive.ComponentExtensionCriterion
import Langlands.Representation.RealReductive.InductionOrthogonalSum
import Langlands.Representation.Archimedean.FiniteIndexUnitaryGeneration

/-! # Generating normalized induction from a single component constituent -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Langlands.Archimedean Function
open scoped Classical InnerProductSpace
namespace Langlands.RealReductive
universe u v w i
set_option maxHeartbeats 1800000

/-- An isometric subgroup embedding whose translates span the ambient space algebraically. -/
def HilbertRepresentation.IsGeneratingRestriction {G : Type v} [Group G] [TopologicalSpace G]
    (π : HilbertRepresentation.{v,w} G) {H : Subgroup G} (ρ : HilbertRepresentation.{v,i} H) : Prop :=
  ∃ J : ρ.Space →ₗᵢ[ℂ] π.Space,
    (∀ (h : H) x, J (ρ.action h x) = π.action h (J x)) ∧
    ∀ W : Submodule ℂ π.Space, (∀ g x, π.action g (J x) ∈ W) → W = ⊤

namespace ParabolicPair
open private commute_starProjection from Langlands.Representation.Archimedean.FiniteIndexUnitaryGeneration
open private componentInductionInclusion componentInductionCompression inclusion_sum inclusion_equivariant
  from Langlands.Representation.RealReductive.ParabolicCosetResolution
open private normalizedInductionIsometry from Langlands.Representation.RealReductive.InductionOrthogonalSum
attribute [local instance] RealReductiveGroup.connectedComponentNormal
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  {P : ParabolicPair R} {σ : HilbertRepresentation.{v,w} P.zeroLeviSubgroup}
  {τ : HilbertRepresentation.{v,i} P.componentPair.zeroLeviSubgroup}
local notation "M" => P.zeroLeviSubgroup
local notation "H" => Subgroup.connectedComponentOfOne G
local notation "Q" => P.componentPair
local notation "m₀" => P.compactLeviToZeroLevi
local notation "p" => MonoidHom.comp (QuotientGroup.mk' H) P.zeroLeviSubgroup.subtype
local notation "N" => MonoidHom.ker p

private theorem exists_component_reconstruction [Fintype (G ⧸ H)]
    (hi : σ.IsIrreducible) (hu : σ.IsUnitary) (hn : Nontrivial τ.Space)
    (j : τ.Space →ₗᵢ[ℂ] σ.Space) (hj : ∀ x y, j (τ.action x y) = (P.componentCoefficient σ).action x (j y))
    (s : G ⧸ H → P.compactLevi) (hs : ∀ a, p (m₀ (s a)) = a) :
    ∃ r : σ.Space →L[ℂ] τ.Space, (∀ t x, r ((P.componentCoefficient σ).action t x) = τ.action t (r x)) ∧
      ∀ y, ∑ a, σ.action (m₀ (s a)) (j (r (σ.action (m₀ (s a))⁻¹ y))) = y := by
  let C := LinearMap.range j.toLinearMap
  have hc : IsClosed (C : Set σ.Space) := j.isometry.isClosedEmbedding.isClosed_range
  let : CompleteSpace C := hc.completeSpace_coe
  have hC (g : M) (hg : g ∈ N) : ∀ v ∈ C, σ.action g v ∈ C := by
    have h0 : (g : G) ∈ H := (QuotientGroup.eq_one_iff _).mp hg
    let x : (Q).zeroLeviSubgroup := ⟨⟨g,h0⟩,(P.componentPair_zeroLevi _).mpr g.property⟩
    rintro _ ⟨y,rfl⟩
    exact ⟨_,hj x y⟩
  have hne : C ≠ ⊥ := by
    obtain ⟨x,hx⟩ := exists_ne (0 : τ.Space)
    intro h
    have hm : j x ∈ C := ⟨x,rfl⟩
    exact hx (j.injective (((Submodule.mem_bot ℂ).mp (h ▸ hm)).trans (map_zero j).symm))
  let d := QuotientGroup.quotientKerEquivOfSurjective p (fun a => ⟨m₀ (s a),hs a⟩)
  let : Fintype (M ⧸ N) := Fintype.ofEquiv _ d.toEquiv.symm
  obtain ⟨c,hc',he⟩ := exists_eq_scalar_of_finiteIndexConjugateStarProjection σ.action hu N hi C hC hne
  have hc0 : c ≠ 0 := by intro h; norm_num [h] at hc'
  let r := j.equivRange.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp C.orthogonalProjectionOnto
  have hr (y : σ.Space) : j (r y) = C.starProjection y :=
    congrArg Subtype.val (j.equivRange.apply_symm_apply (C.orthogonalProjectionOnto y))
  refine ⟨c⁻¹ • r,fun t x => ?_,fun y => ?_⟩
  · simp only [smul_apply,map_smul]
    apply congrArg (fun z => c⁻¹ • z)
    apply j.injective
    rw [hj,hr,hr]
    have ht : P.componentZeroLeviInclusion t ∈ N :=
      (QuotientGroup.eq_one_iff _).mpr t.val.property
    exact DFunLike.congr_fun (commute_starProjection σ.action hu N C hC ht).eq x
  · simp only [smul_apply, map_smul, hr, ← Finset.smul_sum]
    rw [← Equiv.sum_comp d.toEquiv]
    rw [finiteIndexConjugateSum,finsum_eq_sum_of_fintype] at he
    have hy := DFunLike.congr_fun he y
    simp only [sum_apply,smul_apply,ContinuousLinearMap.id_apply] at hy
    refine Eq.trans (congrArg (fun z => c⁻¹ • z) (Eq.trans (Finset.sum_congr rfl ?_) hy))
      (inv_smul_smul₀ hc0 y)
    intro a _
    have ha : QuotientGroup.mk (m₀ (s (d a))) = a := d.injective (hs _)
    conv_rhs => rw [← ha,quotientConjugate_mk]
    rfl

/-- The full group translates of the induction of any one component constituent
span the full normalized induction. No orthogonality of the translates is required. -/
theorem IsComponentConstituent.isGeneratingRestriction (ht : P.IsComponentConstituent σ τ)
    (ν : P.ComplexDual) (hI : R.IsInnerType) (hi : σ.IsIrreducible) (hu : σ.IsUnitary) :
    (P.normalizedInduction σ ν).IsGeneratingRestriction ((Q).normalizedInduction τ ν) := by
  let : Finite (G ⧸ H) := (compactCartanIdentityComponent R).2.2.1
  let := Fintype.ofFinite (G ⧸ H)
  obtain ⟨s,hs⟩ := P.exists_compactLevi_section hI (U := H) le_rfl
  obtain ⟨j,hj⟩ := ht.2
  obtain ⟨r,hr,hrec⟩ := exists_component_reconstruction (τ := τ) hi hu ht.1.1 j hj s hs
  let J := normalizedInductionIsometry P.componentPair (σ := τ) (τ := P.componentCoefficient σ) ν j hj
  let e := P.componentInductionEquiv σ ν hI hu
  refine ⟨e.symm.toLinearIsometry.comp J,fun g x => ?_,fun W hW => ?_⟩
  · exact (inclusion_equivariant P σ ν hI hu τ j.toContinuousLinearMap hj g x).symm
  · apply Submodule.eq_top_iff'.mpr
    intro y
    rw [← inclusion_sum P σ ν hI hu τ j.toContinuousLinearMap r hj hr (U := H) s hrec y]
    exact Submodule.sum_mem _ fun a _ => hW _ _

end ParabolicPair
end Langlands.RealReductive
