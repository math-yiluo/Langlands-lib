import Langlands.Stabilization.Geometric.RecursiveCentralSources
import Langlands.Stabilization.Geometric.Descent.CoefficientCases

/-! # Restricting the simultaneous coefficient system by induction rank -/

noncomputable section

open Langlands.Global
open scoped Classical
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v w r s z

namespace Langlands.Stabilization.Geometric.CoefficientSystem

variable {F : Type u} [Field F] [NumberField F] (M : CoefficientSystem.{u,v,w,r} F)

/-- Keep all levels at or below the bound on derived dimension and
quasi-split status. The proper auxiliary groups have strictly lower rank. -/
def throughRank (n : ℕ) : CoefficientSystem.{u,v,w,r} F where
  settings := {A ∈ M.settings | A.G.inductionRank ≤ n}
  transfers i := M.transfers ⟨i.val,i.property.1⟩
  invariant i := M.invariant ⟨i.val,i.property.1⟩
  closed i e := ⟨M.closed ⟨i.val,i.property.1⟩ e,
    le_trans ((coefficientInduction M).1 ⟨i.val,i.property.1⟩ e).le i.property.2⟩

variable {M} {n : ℕ}

def rankIndex (i : ↥(M.throughRank n).settings) : ↥M.settings :=
  ⟨i.val,i.property.1⟩

theorem Inputs.throughRank (hs : M.Inputs) (n : ℕ) : (M.throughRank n).Inputs :=
  fun i => hs (rankIndex i)

def CentralActions.throughRank (U : M.CentralActions) (n : ℕ) :
    (M.throughRank n).CentralActions where
  hecke i := U.hecke (rankIndex i)
  Q i := U.Q (rankIndex i)
  shift i := U.shift (rankIndex i)
  part i := U.part (rankIndex i)
  test i := U.test (rankIndex i)
  orbital i := U.orbital (rankIndex i)
  invariant i := U.invariant (rankIndex i)
  transfer i := U.transfer (rankIndex i)

namespace Resolved

variable (X : M.Resolved) {A : CoefficientCase.{u,v,w,r} F}

/-- Copy the actual lower coefficients of the same solution. -/
def rankLower (n : ℕ) (i : ↥(M.throughRank n).settings) : (M.throughRank n).Lower i :=
  let b := X.b (rankIndex i)
  ⟨b.coeff,b.ell,b.finite⟩

def throughRank (n : ℕ) : (M.throughRank n).Resolved where
  b := X.rankLower n
  solves i := X.solves (rankIndex i)
  supported i := X.supported (rankIndex i)
  closed := by
    rintro _ ⟨i,rfl⟩ e
    let j := (M.throughRank n).next i e
    exact ⟨(M.throughRank n).families j (X.rankLower n j), ⟨j,rfl⟩, X.solves (rankIndex i) e⟩

theorem mem_throughRank :
    A ∈ (X.throughRank n).cases ↔ A ∈ X.cases ∧ A.G.inductionRank ≤ n := by
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨⟨rankIndex i,rfl⟩,i.property.2⟩
  · rintro ⟨⟨i,rfl⟩,hi⟩
    exact ⟨⟨i.val,i.property,hi⟩,rfl⟩

variable {X}

def RawFamilies.throughRank (P : X.RawFamilies) (n : ℕ) : (X.throughRank n).RawFamilies where
  K ha := P.K ((X.mem_throughRank.mp ha).1)
  a ha := P.a ((X.mem_throughRank.mp ha).1)
  source ha := P.source ((X.mem_throughRank.mp ha).1)
  finite ha := P.finite ((X.mem_throughRank.mp ha).1)

open Descent

/-- At every retained case the proper Levi expansions are inherited
because their groups have strictly smaller derived dimension. -/
def FiniteExpansions.throughRank [DecidableEq (Place F)] (E : X.FiniteExpansions.{u,v,w,r,s,z} A)
    (ha : A.G.inductionRank ≤ n) : (X.throughRank n).FiniteExpansions.{u,v,w,r,s,z} A where
  L := E.L
  W := E.W
  formula := E.formula
  globalImage := E.globalImage
  target := E.target
  T := E.T
  levi := E.levi
  P := E.P
  expansions := { E.expansions with
    member := fun j => X.mem_throughRank.mpr ⟨E.expansions.member j,
      le_trans (InductionStep.rank_lt (.inl (E.L.levi j).proper)).le ha⟩ }
  weighted := E.weighted
  discrete := E.discrete

variable (X)

/-- A comparison on each bounded system may use the elliptic comparison
on all smaller groups of the original system. -/
theorem comparison_by_rank
    (step : ∀ n, (∀ B ∈ (X.throughRank n).cases,
      InductionHypothesis B.G (EllipticCase.toCoefficientCase ⁻¹' X.cases)) →
      ∀ B ∈ (X.throughRank n).cases, B.C.UnipotentComparison ∧ B.C.EllipticComparison)
    (ha : A ∈ X.cases) : A.C.UnipotentComparison ∧ A.C.EllipticComparison := by
  induction A using (measure fun B : CoefficientCase.{u,v,w,r} F =>
      B.G.inductionRank).wf.induction with
  | h A ih =>
    refine step A.G.inductionRank ?_ A (X.mem_throughRank.mpr ⟨ha,le_rfl⟩)
    intro B hb e he hs
    have hl : e.group.inductionRank < A.G.inductionRank :=
      lt_of_lt_of_le hs.rank_lt (X.mem_throughRank.mp hb).2
    exact (ih e.toCoefficientCase hl he).2

end Resolved
end Langlands.Stabilization.Geometric.CoefficientSystem
