import Langlands.Endoscopy.GenericIntertwining.RationalRepresentatives
import Langlands.Endoscopy.GenericIntertwining.RationalEntries
import Langlands.Endoscopy.GenericIntertwining.SignedApplication

/-! # The Whittaker equation along one chain of rational parabolics -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.AlgebraicGeometry.PointTopology Langlands.GroupScheme

namespace Langlands.Endoscopy.GenericIntertwining

open ClassicalTable SignedPermutation Induction MeasureTheory HarmonicAnalysis.SmoothWeakIntegral

universe u v

namespace RationalWeyl

open Plancherel.DynamicOppositeStandardIntertwining Plancherel.DynamicCommonLeviComposition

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
    {χ ψ ξ : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G}

variable {K : OpenSubgroup (RationalPoint k G.X)} {m : ℕ}
    {a : Lift (datum χ) (datum ψ)} {b : Lift (datum ψ) (datum ξ)}
    {w : Lift (datum χ) (datum ξ)}


variable [MeasurableSpace k] [BorelSpace k]

local instance pointCountable : SecondCountableTopology Γ :=
  let _ := Aubert.General.localField_secondCountableTopology k
  Aubert.General.rationalPoint_secondCountableTopology k G

local instance pointMeasurable : MeasurableSpace Γ := borel _
local instance pointBorel : BorelSpace Γ := ⟨rfl⟩

variable {U : Subgroup (RationalPoint k G.X)} {ρ : U →* ℂˣ} {V : Type v}
    [AddCommGroup V] [Module ℂ V] {p : LiftProduct a b w} {X : w.Segment ρ V}
    {v σ : SignedPermutation m} {r : Root m}

/-- Either the reduction in stages or a compact test at the maximal operator. -/
def MaximalInput (X : w.Segment ρ V) (c : ℂ) : Prop :=
  X.Reduces [c] ∨ ∃ (_ : MeasurableSpace w.domain) (μ₀ : Measure w.domain),
    Lift.TestStep ρ w μ₀ X c

omit [MeasurableSpace k] [BorelSpace k] in
theorem MaximalInput.coefficient {c : ℂ} (h : MaximalInput X c) : X.Coefficient c := by
  rcases h with h | ⟨_, _, h⟩
  · intro f
    simpa only [List.prod_singleton] using h.coefficient f
  · exact h.coefficient

/-- Geometric data and scalar entry formulas for one factorization. -/
structure EntryStep (i : S.toGrp ⟶ G) (K : OpenSubgroup Γ) (C : RootEntries m k)
    (q : p.Split X) (v σ : SignedPermutation m) (r : Root m) where
  s : cocharacterLattice S
  t : cocharacterLattice S
  e : cocharacterLattice S
  d₀ : BlockWeights m
  d₁ : BlockWeights m
  d₂ : BlockWeights m
  positions : Positions i s t e χ ψ ξ a.rep b.rep
  pairings : BlockPairings i s t e d₀ d₁ d₂ v σ
  mem : b.rep ∈ K
  first : EntryChart C (inversions v) a K
  second : EntryChart C {r} b K
  full : EntryChart C (inversions σ) w K
  smooth : IsSmooth X.π
  left : first.Integrates X.π q.first
  right : second.Integrates (a.act X.π) q.second
  total : full.Integrates X.π X.J

variable {C : RootEntries m k} {q : p.Split X}

theorem EntryStep.eq_comp (L : Level i K) (move : MaximalMove v σ r)
    (c : EntryStep i K C q v σ r) :
    X.J = ((datum ξ).map (p.align X.π)).comp (q.second.comp q.first) :=
  c.positions.eq_comp c.pairings L q move c.mem c.first c.second c.full c.smooth
    c.left c.right c.total

section Representatives

variable [Mono i.hom.hom.left] {s t e : cocharacterLattice S} {d₀ d₁ d₂ : BlockWeights m}

/-- With the two outer chambers transported by relative Weyl classes, the
chosen representatives automatically satisfy the position and level conditions. -/
def BlockPairings.entryStep (H : BlockPairings i s t e d₀ d₁ d₂ v σ) (L : Level i K)
    (x y : relativeWeylGroup i) {w : Lift (datum (transport x⁻¹ s)) (datum (transport y e))}
    {p : LiftProduct (H.first L x y) (H.second L x y) w} {X : w.Segment ρ V} (q : p.Split X)
    (ca : EntryChart C (inversions v) (H.first L x y) K)
    (cb : EntryChart C {r} (H.second L x y) K) (cw : EntryChart C (inversions σ) w K)
    (hπ : IsSmooth X.π) (hl : ca.Integrates X.π q.first)
    (hr : cb.Integrates ((H.first L x y).act X.π) q.second) (hX : cw.Integrates X.π X.J) :
    EntryStep i K C q v σ r :=
  ⟨s, t, e, d₀, d₁, d₂, H.positions L x y, H, (H.mem L x y).2, ca, cb, cw, hπ, hl, hr, hX⟩

end Representatives

/-- One sequence of maximal steps. The induction uses only the factorizations
along this sequence. Its base case is one maximal step. -/
inductive Chain (i : S.toGrp ⟶ G) (K : OpenSubgroup Γ) (C : RootEntries m k) (c : Root m → ℂ)
    (ρ : U →* ℂˣ) (V : Type v) [AddCommGroup V] [Module ℂ V] :
    ∀ {χ ξ : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G} {w : Lift (datum χ) (datum ξ)},
      SignedPermutation m → w.Segment ρ V → Prop where
  | single {χ ξ : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G} {w : Lift (datum χ) (datum ξ)}
      {σ : SignedPermutation m} {r : Root m} {X : w.Segment ρ V}
      (move : MaximalMove (initial m) σ r) (step : MaximalInput X (c r)) : Chain i K C c ρ V σ X
  | snoc {χ ψ ξ : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G}
      {a : Lift (datum χ) (datum ψ)} {b : Lift (datum ψ) (datum ξ)}
      {w : Lift (datum χ) (datum ξ)} {p : LiftProduct a b w} {X : w.Segment ρ V}
      {v σ : SignedPermutation m} {r : Root m} (q : p.Split X) (move : MaximalMove v σ r)
      (chart : EntryStep i K C q v σ r) (previous : Chain i K C c ρ V v q.left)
      (step : MaximalInput q.right (c r)) : Chain i K C c ρ V σ X

variable {c : Root m → ℂ}

theorem Chain.coefficient (L : Level i K) (path : Chain i K C c ρ V σ X) :
    X.Coefficient (∏ j ∈ inversions σ, c j) := by
  induction path with
  | single move step =>
    rw [move.inversions_eq.1, Finset.prod_insert move.inversions_eq.2, inversions_initial,
      Finset.prod_empty, mul_one]
    exact step.coefficient
  | snoc q move chart _ step ih =>
    rw [move.inversions_eq.1, Finset.prod_insert move.inversions_eq.2, mul_comm]
    exact q.coefficient ih step.coefficient (chart.eq_comp L move)

theorem Chain.whittaker (L : Level i K) (path : Chain i K C c ρ V σ X)
    {l : List (Root m)} (hl : l.Nodup) (he : l.toFinset = inversions σ)
    (f : (datum χ).sections X.π) :
    (l.map c).prod * X.target.val (X.J f) = X.source.val f := by
  rw [← List.prod_toFinset _ hl, he]
  exact path.coefficient L f

end RationalWeyl

end Langlands.Endoscopy.GenericIntertwining
