import Langlands.Stabilization.Geometric.Descent.StableSliceData
import Langlands.Stabilization.Geometric.Descent.StableFibre
import Langlands.Stabilization.Geometric.Descent.SystemSlice

/-! # Stable descent with the global component orbit -/

noncomputable section

open Langlands.Global Langlands.GroupScheme Langlands.GroupScheme.AlgebraicFundamentalGroup
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe v w r

namespace Langlands.Stabilization.Geometric.Descent

variable {F : Type} [Field F] [NumberField F] {G Q : GlobalKGroup F}
    {P : CoefficientSystem.{0,v,w,r} F} {X : P.Resolved}
    {S : Finset (Place F)} {q : GlobalCentralExtension G Q} {χ : q.globalKernel.Character}
    {T : GeometricTests χ S} {A : DistributionBasis χ S T} {e : A.ΔE}
    {C : CoefficientFamilies.{0,v,w,r} A}

/-- Local representative in the stable block, on the specified quasi-split component.
The projection equality retains the index identifications at every place. -/
structure StableBase (A : DistributionBasis χ S T) (e : A.ΔE) where
  i : G.Index
  ambient : IsQuasiSplit (G.component i).G
  stable : e ∈ A.Δ
  y : q.globalKernel.domain S (G.indices S i)
  semisimple : ∀ v : S, ((G.localGroup v.val).component (G.indices S i v)).Semisimple (y.val v)
  block : ∃ c ∈ e.1.val, c.val = q.globalKernel.orbit (q.globalKernel.domain S) (G.indices S i) y.val
  x : Q.ComponentPoints S (Q.indices S (q.index i))
  projects : (⟨q.indicesAt S (G.indices S i), q.pointsAt S (G.indices S i) y.val⟩ : Q.Points S) =
    ⟨Q.indices S (q.index i), x⟩
  quasiSplit : ∀ v : S, IsQuasiSplit (descendant
    ((Q.localGroup v.val).component (q.indicesAt S (G.indices S i) v)).reductive
    (q.pointsAt S (G.indices S i) y.val v) ((q.localExtension v.val).map (G.indices S i v)))

namespace StableBase

variable (B : StableBase A e)

abbrev Fibre := StableFibre Q S (q.index B.i) B.x

/-- A lift upstairs of a global representative of this particular stable class. -/
structure Representative (d : B.Fibre) where
  s : (G.component B.i).points
  semisimple : (G.component B.i).Semisimple s
  matchesAt : StableLiftAt Q S (q.index B.i) B.x (rationalPoints.map (q.map B.i) s)
  represents : d.val = {t | StableConjugate (Q.component (q.index B.i)).reductive
    (rationalPoints.map (q.map B.i) s) t}

variable {B} {d : B.Fibre} (p : B.Representative d)

def Representative.image := rationalPoints.map (q.map B.i) p.s

def Representative.indicator : ℂ := stableIndicator (Q.component (q.index B.i)).reductive S p.image

/-- Choose a descendant, one possible Jordan coordinate and the group data for
its Tamagawa factor. Its coefficients belong to the same simultaneous system. -/
structure Term (X : P.Resolved) (p : B.Representative d) where
  H : GlobalKGroup F
  l : H.Index
  E : GlobalDescendant q p.s H l
  slice : StableSliceData.{0,v,w,r} A e E
  mem : (⟨H, E.center, E.character χ, S, slice.U, slice.D, slice.C⟩ : CoefficientCase F) ∈ X.cases
  a : ↥slice.D.Δunip
  jordan : a ∈ slice.orbit.val
  choice : Choice F (descendant (Q.component (q.index B.i)).reductive p.image (q.map B.i))

namespace Term

variable {p} (Y : Term X p)

theorem decomposition : A.endoscopic e = Y.slice.R.stable Y.a :=
  (Y.slice.jordan_iff _).mpr Y.jordan

def weight (b : Choice F (G.component B.i).G) : ℂ :=
  stableWeight (Q.component (q.index B.i)).reductive S p.image (q.map B.i) b Y.choice

def inner : ℂ := Y.slice.valueAt Y.a

theorem inner_of_simplyConnectedDerived (hsc : Q.toMultipleGroup.SimplyConnectedDerived) :
    Y.inner = Y.slice.C.bEll ⟨Y.l, Y.slice.descendant⟩ Y.a.val :=
  Y.slice.valueAt_of_simplyConnectedDerived hsc Y.a

end Term

end StableBase

/-- Coherent coefficient choices for the stable sum at the given representative.
Only the nonzero indicator branch requires a descendant coefficient family. -/
structure StableSum (X : P.Resolved) (C : CoefficientFamilies.{0,v,w,r} A) (B : StableBase A e) where
  ambient : (⟨G, q.globalKernel, χ, S, T, A, C⟩ : CoefficientCase F) ∈ X.cases
  choice : Choice F (G.component B.i).G
  rep : ∀ d : B.Fibre, B.Representative d
  term : ∀ d, (rep d).indicator ≠ 0 → StableBase.Term X (rep d)

namespace StableSum

variable {B : StableBase A e} (Z : StableSum X C B)

def summand (d : B.Fibre) : ℂ :=
  if h : (Z.rep d).indicator ≠ 0 then (Z.term d h).weight Z.choice * (Z.term d h).inner else 0

def value : ℂ := ∑ᶠ d, Z.summand d

/-- The stable identity including finite support of the weighted sum. -/
def Formula : Prop := (Function.support Z.summand).Finite ∧ C.bEll ⟨B.i, B.ambient⟩ e = Z.value

theorem descent_iff_of_no_lift (hn : ¬ ∃ s, StableLiftAt Q S (q.index B.i) B.x s) :
    Z.Formula ↔ C.bEll ⟨B.i, B.ambient⟩ e = 0 := by
  have : IsEmpty B.Fibre := stableFibre_isEmpty_iff.mpr hn
  rw [Formula, value, stableFibre_sum_of_no_lift hn]
  exact and_iff_right (Set.toFinite _)

theorem descent_iff_of_lift (hS : S.Nonempty) (hsc : Q.toMultipleGroup.SimplyConnectedDerived)
    (d : B.Fibre) : Z.Formula ↔ C.bEll ⟨B.i, B.ambient⟩ e = Z.summand d := by
  have : Subsingleton B.Fibre := stableFibre_subsingleton semisimpleCentralizer hS hsc
  rw [Formula, value, stableFibre_sum_of_lift semisimpleCentralizer hS hsc _ d]
  exact and_iff_right (Set.toFinite _)

theorem descent_iff_of_zero (hS : S.Nonempty) (hsc : Q.toMultipleGroup.SimplyConnectedDerived)
    (d : B.Fibre) (hd : (Z.rep d).indicator = 0) :
    Z.Formula ↔ C.bEll ⟨B.i, B.ambient⟩ e = 0 := by
  rw [Z.descent_iff_of_lift hS hsc d, summand, dite_eq_right (not_not.mpr hd)]

theorem descent_iff_of_nonzero (hS : S.Nonempty) (hsc : Q.toMultipleGroup.SimplyConnectedDerived)
    (d : B.Fibre) (hd : (Z.rep d).indicator ≠ 0) :
    Z.Formula ↔ C.bEll ⟨B.i, B.ambient⟩ e =
      (Z.term d hd).weight Z.choice *
        (Z.term d hd).slice.C.bEll ⟨_, (Z.term d hd).slice.descendant⟩ (Z.term d hd).a.val := by
  rw [Z.descent_iff_of_lift hS hsc d, summand, dite_eq_left hd,
    (Z.term d hd).inner_of_simplyConnectedDerived hsc]

end StableSum

end Langlands.Stabilization.Geometric.Descent
