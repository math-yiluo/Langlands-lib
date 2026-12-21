import Langlands.Endoscopy.GenericIntertwining.RationalWeyl
import Langlands.Representation.Plancherel.SpecialCompactCommonLeviSplittingProof
import Langlands.GroupScheme.Rational.CocharacterCentralizerPointDetection
import Langlands.GroupScheme.Dynamic.EqualCentralizerDeterminantBalance

/-! # Compact subgroup factorizations for the rational Weyl integral -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.AlgebraicGeometry.PointTopology Langlands.GroupScheme

namespace Langlands.Endoscopy.GenericIntertwining.RationalWeyl

open Plancherel.DynamicOppositeStandardIntertwining Plancherel.DynamicCommonLeviComposition

universe u

set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

attribute [local instance]
  dynamicOppositeStandardIntertwiningIsAffine
  dynamicOppositeStandardIntertwiningTopologicalSpace
  dynamicOppositeStandardIntertwiningT2Space
  dynamicOppositeStandardIntertwiningIsTopologicalGroup
  dynamicOppositeStandardIntertwiningT2Space2
  dynamicOppositeStandardIntertwiningLocallyCompactSpace
  dynamicOppositeStandardIntertwiningNonarchimedeanGroup

variable {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    {G : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]

local notation "Γ" => RationalPoint k G.X
open Plancherel.StandardIntertwining.CommonLeviSplitting

variable {S : CommGroupScheme (Spec (CommRingCat.of k))} {i : S.toGrp ⟶ G}
    {χ ψ : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G}

/-- The cocharacter factors through the indicated torus. -/
def OnTorus (i : S.toGrp ⟶ G) (χ : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G) : Prop :=
  ∃ t : cocharacterLattice S, χ = CommGroupScheme.groupHom t ≫ i

/-- Weyl representatives and standard parabolic factorizations at the chosen level. -/
structure Level (i : S.toGrp ⟶ G) (K : OpenSubgroup Γ) : Prop where
  reductive : IsConnectedReductive G
  torus : IsMaximalSplitTorus i
  representatives : BruhatTits.SpecialCompact.HasWeylRepresentatives i K.toSubgroup
  parabolics : ∃ d : cocharacterLattice S, IsGenericCocharacter i d ∧
    BruhatTits.SpecialCompact.HasParabolicFactorization i d K.toSubgroup

variable {K : OpenSubgroup (RationalPoint k G.X)} (L : Level i K)
    (a : Lift (datum χ) (datum ψ))

/-- A lift reversed on its two actual Levi groups. -/
def reverse : Lift (datum ψ) (datum χ) where
  rep := a.rep⁻¹
  carries x := by
    rw [a.carries]
    simp [mul_assoc]

omit [LocallyOfFiniteType G.X.hom] in
theorem levi_moved : levi (moved χ a.rep) = levi ψ := by
  ext x
  have h := Dynamic.mem_centralizer_conj χ a.rep (x := a.rep⁻¹ * x * a.rep)
  simp only [constantPoint_self, ← mul_assoc, mul_inv_cancel, one_mul, mul_inv_cancel_right] at h
  change x ∈ levi (moved χ a.rep) ↔ x ∈ levi ψ
  refine h.symm.trans ?_
  have hx := a.carries (a.rep⁻¹ * x * a.rep)
  simp only [← mul_assoc, mul_inv_cancel, one_mul, mul_inv_cancel_right] at hx
  exact hx

include L in
omit [LocallyOfFiniteType G.X.hom] in
theorem centralizer_eq (hχ : OnTorus i (moved χ a.rep)) (hψ : OnTorus i ψ) :
    Dynamic.centralizer (moved χ a.rep) = Dynamic.centralizer ψ := by
  let _ := L.reductive.smooth
  let _ := L.reductive.connectedSpace
  have he := levi_moved a
  obtain ⟨s, hs⟩ := hχ
  obtain ⟨t, ht⟩ := hψ
  rw [hs, ht] at he ⊢
  exact dynamicCentralizer_eq_of_rationalPoints_eq L.torus.isSplitSubtorus.1 i s t he

include L in
theorem splitsAlong (hχ : OnTorus i (moved χ a.rep)) (hψ : OnTorus i ψ) :
    SplitsAlong K (moved χ a.rep) ψ := by
  have he := centralizer_eq L a hχ hψ
  obtain ⟨s, hs⟩ := hχ
  obtain ⟨t, ht⟩ := hψ
  rw [hs, ht] at he ⊢
  obtain ⟨d, hd, hp⟩ := L.parabolics
  let _ := L.reductive.smooth
  apply specialCompactSplitsAlong L.reductive L.torus hd K L.representatives hp
  intro α hα
  exact latticePairing_eq_zero_iff_of_centralizer_eq L.torus.isSplitSubtorus.1 i s t he α hα.2

omit [LocallyOfFiniteType G.X.hom] in
theorem factors_at_level (hs : SplitsAlong K (moved χ a.rep) ψ)
    (n : (datum ψ).N) (hn : (n : Γ) ∈ K) :
    ∃ k ∈ a.kernel, ∃ u : complement a, ((u : (datum ψ).N) : Γ) ∈ K ∧ n = k * u := by
  obtain ⟨x, hx, -, y, hy, hyK, e⟩ := hs.second n n.property hn
  refine ⟨⟨x, hx.2⟩, ?_, ⟨⟨y, hy.2⟩, hy.1⟩, hyK, Subtype.ext e⟩
  change x ∈ movedRadical (radical χ) a.rep
  rw [moved_radical]
  exact hx.1

end Langlands.Endoscopy.GenericIntertwining.RationalWeyl
