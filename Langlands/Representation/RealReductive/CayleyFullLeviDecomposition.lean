import Langlands.Representation.RealReductive.CartanCuspidalParabolic
import Langlands.Representation.RealReductive.CayleyWallDecomposition
import Langlands.Representation.RealReductive.InducedCharacterFullLeviEvaluation

/-! # Full-Levi realization of a sum of fine limits -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Langlands.RealReductive
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v w i
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G}

namespace RealReductiveGroup

/-- With a compact Cartan, the cuspidal pair of split part zero has the
entire group as both Levi and zero Levi, also for disconnected inner type. -/
theorem HasCompactCartan.exists_cuspidal_fullLevi (ht : R.HasCompactCartan)
    (hI : R.IsInnerType) : R.zeroGroup = ⊤ ∧
      ∃ P : ParabolicPair R, P.IsCuspidal ∧ P.splitPart = ⊥ ∧ P.leviSubgroup = ⊤ := by
  obtain ⟨t,ht⟩ := ht
  constructor
  · have hz := R.lieSplitComponent_eq_bot_of_isCompactCartan ht
    obtain ⟨e,he⟩ := ((splitComponentProduct A G R).2.2 hI).1.2
    refine eq_top_iff.mpr fun g _ => ?_
    obtain ⟨⟨m,a⟩,rfl⟩ := e.surjective g
    obtain ⟨X,hX,hg⟩ := R.mem_splitComponent.mp a.property
    have hx : X = 0 := (Submodule.mem_bot ℝ).mp (hz ▸ hX)
    rw [hx, R.exp_zero] at hg
    rw [he]
    change (m : G) * (a : G) ∈ R.zeroGroup
    rw [← hg, mul_one]
    exact m.property
  · obtain ⟨X,hX,hreg⟩ := exists_cartan_splitRegular ht.isThetaStableCartan
    obtain ⟨P,hc,_,hs⟩ := exists_cuspidalParabolic_of_cartan_splitRegular ht.isThetaStableCartan hX hreg
    have hb : t.toSubmodule ⊓ R.pSpace = ⊥ := by
      refine eq_bot_iff.mpr fun Y hY => ?_
      exact (Submodule.disjoint_def.mp R.isCompl_realKAlgebra_pSpace.disjoint) Y (ht.2 hY.1) hY.2
    rw [hb, Submodule.map_bot] at hs
    refine ⟨P,hc,hs,eq_top_iff.mpr fun g _ => P.mem_leviSubgroup.mpr fun Y hY => ?_⟩
    have hy : Y = 0 := (Submodule.mem_bot ℝ).mp (hs ▸ hY)
    simp [hy]

end RealReductiveGroup

namespace ParabolicPair
variable (P : ParabolicPair R)

/-- View a representation of the group as a coefficient of its full Levi
when the norm-one subgroup is all of the group. -/
def fullLeviCoefficient (hP : P.leviSubgroup = ⊤) (h₀ : R.zeroGroup = ⊤)
    (τ : HilbertRepresentation.{v,w} G) : HilbertRepresentation.{v,w} P.zeroLeviSubgroup :=
  τ.comapEquiv ((R.fullSliceEquiv h₀).symm.trans (P.fullLeviZeroGroupEquiv hP)).symm

theorem isUnitary_fullLeviCoefficient (hP : P.leviSubgroup = ⊤) (h₀ : R.zeroGroup = ⊤)
    {τ : HilbertRepresentation.{v,w} G} (hu : τ.IsUnitary) :
    (P.fullLeviCoefficient hP h₀ τ).IsUnitary := fun g => hu (g : G)

theorem isFineLimit_fullLeviCoefficient (hP : P.leviSubgroup = ⊤) (h₀ : R.zeroGroup = ⊤)
    {τ : HilbertRepresentation.{v,w} G} (hf : R.IsFineLimit τ) :
    P.zeroLevi.IsFineLimit (P.fullLeviCoefficient hP h₀ τ) :=
  R.isFineLimit_toUnitsEquiv P.zeroLevi
    ((R.fullSliceEquiv h₀).symm.trans (P.fullLeviZeroGroupEquiv hP)) (fun _ => rfl) rfl hf

variable (σ : HilbertRepresentation.{v,w} P.zeroLeviSubgroup) (ν : P.ComplexDual)

set_option maxHeartbeats 1000000 in
/-- Realize the fine limits of a finite orthogonal decomposition on a group
with compact Cartan as irreducible inductions at exponent zero. -/
theorem hasCayleyDecomposition_of_fineLimits (hR : R.IsConnectedRealPoints)
    (ht : R.HasCompactCartan) (hu : (P.normalizedInduction σ ν).IsUnitary)
    {ι : Type i} [Fintype ι] (τ : ι → HilbertRepresentation.{v,w} G)
    (hs : (P.normalizedInduction σ ν).IsOrthogonalSumOf τ)
    (hf : ∀ a, R.IsFineLimit (τ a) ∧ (τ a).IsUnitary) : P.HasCayleyDecomposition σ ν := by
  obtain ⟨h₀,Q,hc,_,hQ⟩ := ht.exists_cuspidal_fullLevi (connectedRealPointsInnerType _ _ R hR)
  let δ (a : ι) := Q.fullLeviCoefficient hQ h₀ (τ a)
  have hδ (a : ι) : (δ a).IsUnitary := Q.isUnitary_fullLeviCoefficient hQ h₀ (hf a).2
  refine P.hasCayleyDecomposition_of_fine σ ν hR hu (fun _ => Q) δ (fun _ => 0) ?_ ?_ (fun _ _ => rfl)
  · refine hs.of_summandIsometries (fun a => (Q.fullLeviInductionEquiv (δ a) 0 hQ (hδ a)).symm) ?_
    intro a g x
    exact Q.fullLeviInductionEquiv_symm_action (δ a) 0 hQ (hδ a) ((R.fullSliceEquiv h₀).symm g) x
  · intro a
    have hl := Q.isFineLimit_fullLeviCoefficient hQ h₀ (hf a).1
    exact ⟨⟨hc, .inr ⟨hl.1,hδ a⟩⟩, .inr hl⟩

/-- A prescribed single wall on a connected group gives the transformed
induction directly, with no hypothesis on the commutant. -/
theorem hasCayleyDecomposition_of_wallSeries [ConnectedSpace G] (hR : R.IsConnectedRealPoints)
    (hd : P.zeroLevi.IsIrreducibleDiscreteSeries σ) (hu : σ.IsUnitary)
    (hw : P.HasOnePairWallSeries σ) : P.HasCayleyDecomposition σ 0 := by
  obtain ⟨ht,τ,hs,hf⟩ := HasOnePairWallSeries.exists_fine_limits.{u,v,w,w} P σ hw hR hd
  exact P.hasCayleyDecomposition_of_fineLimits σ 0 hR ht
    (P.isUnitary_normalizedInduction σ 0 R.isInnerType_of_connectedSpace hu (fun _ => rfl)) τ hs hf

end ParabolicPair
end Langlands.RealReductive
