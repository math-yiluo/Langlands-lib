import Langlands.Endoscopy.Weighted.DiagramToralRestriction

/-! # Recovering the four rows from the first system and the two evaluations -/
noncomputable section
namespace Langlands.Endoscopy.Weighted.DiagramFixedLattice
open Nonstandard DiagramAmbientRegular
open scoped Classical

variable {D M G : BasedDatum.{0,0,0}} (X : DiagramFixedLattice D M G)
  {K : Type} [Field K] (ε : M.X →+ Additive Kˣ) (s : D.Y →+ Additive ℂˣ)

/-- The first root and coroot pairs in the quotient torus. The nontrivial
sign of the dual norm selects the doubled projection of the coroot. -/
def FirstPairs : Prop :=
  Set.range (fun i => (M.datum.root i, M.datum.coroot i)) =
    {p | ∃ o : DiagramRootOrbit X.toral, o.First ε s p.1 ∧
      p.2 = (if o.dualNorm s = 1 then 1 else 2 : ℕ) • X.π (D.datum.coroot o.α)}

/-- A single restricted root comparison with its first coroot. -/
structure Entry (i : M.I) where
  a : D.I
  j : G.I
  row : DiagramRootCase
  indivisible : ¬DiagramHasHalfRoot X.toral a
  first : ∀ x, M.datum.root' i (X.π x) =
    (row.secondRootFactor * row.normFactor) • diagramRootSum (D := D) X.θ
      (Function.minimalPeriod X.θ.indexEquiv a) a x
  coroot : M.datum.coroot i = row.firstCorootFactor • X.π (D.datum.coroot a)
  barred : ∀ y, G.datum.root' j y = row.secondRootFactor • D.datum.root' a (X.g y)

variable {X ε s}

theorem Entry.ray {i : M.I} (r : X.Entry i) : X.toral.OnRay (M.datum.root i) r.j :=
  X.onRay _ _ _ _ r.first r.barred

namespace FirstPairs
variable (h : X.FirstPairs ε s) (hc : HasDiagramCentralizerRoots X.toral ε)

include h hc in
theorem tests : X.Tests ε s := by
  refine ⟨hc, ?_⟩
  ext χ
  constructor
  · rintro ⟨i, rfl⟩
    have hi : (M.datum.root i, M.datum.coroot i) ∈
        Set.range (fun k => (M.datum.root k, M.datum.coroot k)) := ⟨_, rfl⟩
    rw [h] at hi
    obtain ⟨o, ho, _⟩ := hi
    exact ⟨o, ho⟩
  · rintro ⟨o, ho⟩
    let y := (if o.dualNorm s = 1 then 1 else 2 : ℕ) • X.π (D.datum.coroot o.α)
    have he : (χ, y) ∈ Set.range (fun k => (M.datum.root k, M.datum.coroot k)) := by
      rw [h]
      exact ⟨o, ho, rfl⟩
    obtain ⟨i, hi⟩ := he
    exact ⟨i, congrArg Prod.fst hi⟩

include hc in
private theorem single (o : DiagramRootOrbit X.toral) (hv : ((ε o.χ).toMul : K) = 1) :
    ∃ j, G.datum.root' j = diagramRestriction X.toral o.α := by
  rw [← Set.mem_range, hc]
  exact ⟨o.α, ⟨o.χ, o.norm, by rw [diagramRootSign, ite_eq_right o.indivisible]; exact hv⟩, rfl⟩

include hc in
private theorem double (o : DiagramRootOrbit X.toral) (hm : o.Multipliable)
    (hv : ((ε o.χ).toMul : K) = -1) :
    ∃ j, ∀ y, G.datum.root' j y = 2 • D.datum.root' o.α (X.g y) := by
  obtain ⟨β, hb⟩ := hm
  have hh : DiagramHasHalfRoot X.toral β := ⟨o.α, hb⟩
  obtain ⟨ψ, hψ⟩ := (existsUnique_norm X.toralMaps β).exists
  have hr : diagramRestriction X.toral β ∈ Set.range G.datum.root' := by
    rw [hc]
    refine ⟨β, ⟨ψ, hψ, ?_⟩, rfl⟩
    rw [← o.norm_double hb hψ, diagramRootSign, ite_eq_left hh]
    exact hv
  obtain ⟨j, hj⟩ := hr
  refine ⟨j, fun y => ?_⟩
  rw [hj, hb, two_mul, two_smul]
  rfl

include h hc in
/-- The sign of the norm at the point selects the single or doubled
restriction. The dual norm then determines the coroot coefficient. -/
theorem entry (i : M.I) : Nonempty (X.Entry i) := by
  have hi : (M.datum.root i, M.datum.coroot i) ∈
      Set.range (fun k => (M.datum.root k, M.datum.coroot k)) := ⟨_, rfl⟩
  rw [h] at hi
  obtain ⟨o, ho, he⟩ := hi
  change M.datum.coroot i = _ at he
  change o.First ε s (M.datum.root i) at ho
  have first (x : D.Y) : M.datum.toLinearMap o.χ (X.π x) =
      diagramRootSum (D := D) X.θ (Function.minimalPeriod X.θ.indexEquiv o.α) o.α x := o.norm x
  rcases ho with ⟨hv, hr, hs⟩ | ⟨hm, hs, hr, hv⟩
  · obtain ⟨j, hj⟩ := single hc o hv
    have h₁ (x) : M.datum.root' i (X.π x) =
        (1 : ℕ) • diagramRootSum (D := D) X.θ (Function.minimalPeriod X.θ.indexEquiv o.α) o.α x := by
      unfold RootPairing.root'
      rw [hr, first, one_smul]
    have h₂ (y) : G.datum.root' j y = (1 : ℕ) • D.datum.root' o.α (X.g y) := by
      rw [hj, one_smul]; rfl
    rcases hs with ⟨_, hu⟩ | ⟨_, hu⟩
    · rw [ite_eq_left hu] at he
      exact ⟨⟨o.α, j, .typeOne, o.indivisible, h₁, he, h₂⟩⟩
    · have hu' : o.dualNorm s ≠ 1 := by rw [hu]; norm_num
      rw [ite_eq_right hu'] at he
      exact ⟨⟨o.α, j, .typeThree, o.indivisible, h₁, he, h₂⟩⟩
  · rw [ite_eq_left hs] at he
    have h₁ (x) : M.datum.root' i (X.π x) =
        (2 : ℕ) • diagramRootSum (D := D) X.θ (Function.minimalPeriod X.θ.indexEquiv o.α) o.α x := by
      unfold RootPairing.root'
      erw [hr, map_nsmul, LinearMap.smul_apply, first]
    rcases hv with hv | hv
    · obtain ⟨j, hj⟩ := single hc o hv
      refine ⟨⟨o.α, j, .typeTwoPlus, o.indivisible, h₁, he, fun y => ?_⟩⟩
      change G.datum.root' j y = (1 : ℕ) • _
      rw [hj, one_smul]; rfl
    · obtain ⟨j, hj⟩ := double hc o hm hv
      exact ⟨⟨o.α, j, .typeTwoMinus, o.indivisible, h₁, he, hj⟩⟩

end FirstPairs
end Langlands.Endoscopy.Weighted.DiagramFixedLattice
