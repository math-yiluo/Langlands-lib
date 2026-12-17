import Langlands.Representation.RealReductive.OrthogonalSumOrbitCount
import Langlands.Representation.RealReductive.CayleyComponentLimits

/-! # Counting transformed inductions on the identity component of a zero Levi -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped InnerProductSpace
namespace Langlands.RealReductive
universe u v w z i

namespace HilbertRepresentation

/-- The summand projections are linearly independent in the commutant. -/
theorem IsOrthogonalSumOf.card_le_finrank_commutant {G : Type v} [Group G] [TopologicalSpace G]
    {π : HilbertRepresentation.{v,z} G} {ι : Type i} [Fintype ι]
    {δ : ι → HilbertRepresentation.{v,w} G} (hs : π.IsOrthogonalSumOf δ) (hu : π.IsUnitary) :
    Fintype.card ι ≤ Module.finrank ℂ π.commutant := by
  classical
  let := hs.finiteDimensional_commutant hu
  obtain ⟨j,hj,ho,_⟩ := hs
  let p (a : ι) := extendCommutant (j a) (hj a).2 hu 1
  have hdiag (a : ι) (x : (δ a).Space) : (p a).val (j a x) = j a x := by
    have he : (j a).toContinuousLinearMap.adjoint (j a x) = x :=
      DFunLike.congr_fun (j a).adjoint_comp_self x
    exact congrArg (j a) he
  have hoff (a b : ι) (h : a ≠ b) (x : (δ b).Space) : (p a).val (j b x) = 0 := by
    suffices he : (j a).toContinuousLinearMap.adjoint (j b x) = 0 from
      (congrArg (j a) he).trans (map_zero _)
    rw [← inner_self_eq_zero (𝕜 := ℂ), ContinuousLinearMap.adjoint_inner_right]
    exact ho a b h _ _
  suffices hp : LinearIndependent ℂ p from hp.fintype_card_le_finrank
  refine Fintype.linearIndependent_iff.mpr fun c hc a => ?_
  let := (hj a).1.1
  obtain ⟨x,hx⟩ := exists_ne (0 : (δ a).Space)
  have hz : c a • j a x = 0 := by
    have he : (π.commutant.val (∑ b, c b • p b)) (j a x) = 0 := by rw [hc]; rfl
    rw [map_sum, sum_apply, Finset.sum_eq_single a] at he
    · exact (congrArg (c a • ·) (hdiag a x)).symm.trans he
    · intro b _ hba
      change c b • (p b).val (j a x) = 0
      rw [hoff b a hba, smul_zero]
    · exact fun h => (h (Finset.mem_univ a)).elim
  exact (smul_eq_zero.mp hz).resolve_right fun he => hx ((j a).injective (he.trans (map_zero _).symm))

end HilbertRepresentation

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] RealReductiveGroup.connectedComponentNormal
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}

/-- A decomposition on the identity component into fine component limits,
with representatives of at least `n` distinct orbits of types. -/
def RealReductiveGroup.IsFineComponentSum (R : RealReductiveGroup A G)
    (π : HilbertRepresentation.{v,z} G) {ι : Type i} [Fintype ι]
    (δ : ι → HilbertRepresentation.{v,w} (Subgroup.connectedComponentOfOne G)) (n : ℕ) : Prop :=
  (π.restrict (Subgroup.connectedComponentOfOne G)).IsOrthogonalSumOf δ ∧
  (∀ a, R.IsFineComponentLimit (δ a)) ∧
  ∃ s : Fin n → ι, HilbertRepresentation.PairwiseNonconjugate (fun a => δ (s a))

namespace ParabolicPair
variable (S : ParabolicPair R) (σ : HilbertRepresentation.{v,w} S.zeroLeviSubgroup)
  (ν : S.ComplexDual)

theorem HasFineInductionSum.le_finrank_commutant {n : ℕ} (h : S.HasFineInductionSum σ ν n) :
    n ≤ Module.finrank ℂ (S.normalizedInduction σ ν).commutant := by
  obtain ⟨_,_,_,hu,hs,_⟩ := h
  simpa using hs.card_le_finrank_commutant hu

/-- Retain a lower bound on the number of summands when passing from
component limits to fine induction. -/
theorem exists_fineInductionSum_of_fineComponentSum (hI : R.IsInnerType)
    (hi : σ.IsIrreducible) (hu : σ.IsUnitary) (hν : ∀ X, (ν X).re = 0)
    {ι : Type i} [Fintype ι]
    {δ : ι → HilbertRepresentation.{v,w} (Subgroup.connectedComponentOfOne G)} {n : ℕ}
    (hs : R.IsFineComponentSum (S.normalizedInduction σ ν) δ n) :
    ∃ m, n ≤ m ∧ S.HasFineInductionSum σ ν m := by
  obtain ⟨hr,hf,s,hsep⟩ := hs
  obtain ⟨m,hm⟩ := S.exists_fineInductionSum_of_componentLimits σ ν hI hi hu hν hr hf
  refine ⟨m,?_,hm⟩
  obtain ⟨_,_,_,hπ,hfull,_⟩ := hm
  simpa using hfull.card_le_of_pairwiseNonconjugate hπ hr s hsep

section Lift
variable (P : ParabolicPair R) (T : ParabolicPair R) (hle : P.splitPart ≤ T.splitPart)
  (ρ : HilbertRepresentation.{v,w} T.zeroLeviSubgroup) (η : T.ComplexDual)
  {ι : Type i} [Fintype ι]
  {δ : ι → HilbertRepresentation.{v,w} (Subgroup.connectedComponentOfOne P.zeroLeviSubgroup)}
local notation "Q" => P.zeroLeviParabolic T hle
local notation "τ" => P.zeroLeviParabolicCoefficient T hle ρ
local notation "ξ" => P.zeroLeviParabolicInnerParameter T hle η

set_option maxHeartbeats 1800000 in
/-- A bound by distinct component orbits forces equality with the dimension
of the ambient commutant and irreducibility after outer induction. -/
theorem hasFineInductionSum_of_zeroLeviComponentSum (hI : R.IsInnerType)
    (hi : ρ.IsIrreducible) (hu : ρ.IsUnitary) (hη : ∀ X, (η X).re = 0)
    (hclosed : ∀ α ∈ T.positiveRoots, 0 ≤ α (Submodule.inclusion hle P.regularElement))
    {n : ℕ} (hs : P.zeroLevi.IsFineComponentSum ((Q).normalizedInduction τ ξ) δ n)
    (hcount : Module.finrank ℂ (T.normalizedInduction ρ η).commutant ≤ n) :
    Module.finrank ℂ (T.normalizedInduction ρ η).commutant = n ∧ T.HasFineInductionSum ρ η n := by
  have hJ := P.zeroLevi_isInnerType (P.leviGroup_isInnerType adjointTorusCentralizerStatement hI)
  have hi' : (τ).IsIrreducible := by
    refine ⟨hi.1,fun W hc hv => hi.2 W hc ?_⟩
    intro g x hx
    obtain ⟨a,rfl⟩ := (P.zeroLeviParabolicCoefficientEquiv T hle).surjective g
    exact hv a x hx
  have hu' : (τ).IsUnitary := fun g => hu (P.zeroLeviParabolicCoefficientEquiv T hle g)
  have hξ : ∀ X, ((ξ) X).re = 0 := fun X => hη (Submodule.inclusion inf_le_left X)
  obtain ⟨m,hn,hm⟩ := (Q).exists_fineInductionSum_of_fineComponentSum τ ξ hJ hi' hu' hξ hs
  have hf := P.hasFineInductionSum_of_zeroLeviParabolic T hle ρ η hI hi hu hη hclosed hm
    (.inr (hcount.trans hn))
  have hm' := HasFineInductionSum.le_finrank_commutant T ρ η hf
  exact ⟨le_antisymm hcount (hn.trans hm'),(le_antisymm (hm'.trans hcount) hn) ▸ hf⟩

theorem hasCayleyDecomposition_of_zeroLeviComponentSum (hR : R.IsConnectedRealPoints)
    (hi : ρ.IsIrreducible) (hu : ρ.IsUnitary) (hη : ∀ X, (η X).re = 0)
    (hclosed : ∀ α ∈ T.positiveRoots, 0 ≤ α (Submodule.inclusion hle P.regularElement))
    {n : ℕ} (hs : P.zeroLevi.IsFineComponentSum ((Q).normalizedInduction τ ξ) δ n)
    (hcount : Module.finrank ℂ (T.normalizedInduction ρ η).commutant ≤ n) :
    T.HasCayleyDecomposition ρ η :=
  (T.hasCayleyDecomposition_iff_exists_fineInductionSum ρ η hR).mpr
    ⟨n,(P.hasFineInductionSum_of_zeroLeviComponentSum T hle ρ η
      (connectedRealPointsInnerType _ _ R hR) hi hu hη hclosed hs hcount).2⟩

end Lift
end ParabolicPair
end Langlands.RealReductive
