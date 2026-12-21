import Langlands.Stabilization.Geometric.CoefficientCase
import Langlands.Stabilization.Geometric.GeometricForms
import Langlands.Stabilization.Geometric.CoefficientRecursion

/-! Simultaneous geometric coefficient problems with fixed auxiliary choices. -/

noncomputable section

open Langlands.Global
open scoped Classical

universe u v w r

namespace Langlands.Stabilization.Geometric

/-- The group and distribution bases at a single set of places, before any
global coefficients are given. -/
structure GeometricSetting (F : Type u) [Field F] [NumberField F] where
  G : GlobalKGroup F
  Z : GlobalCentralTorus G
  ζ : Z.Character
  V : Finset (Place F)
  T : GeometricTests ζ V
  D : DistributionBasis ζ V T

variable {F : Type u} [Field F] [NumberField F]

/-- The same problem on a specified auxiliary group. -/
def GeometricSetting.auxiliary (A : GeometricSetting F) (E : AuxiliaryTransfer A.D) :
    GeometricSetting F :=
  ⟨E.H, E.center, E.character, A.V, E.tests, E.basis⟩

/-- Invariant coefficients and a fixed choice of proper transfers for each
member of a collection closed under the auxiliary groups. -/
structure CoefficientSystem (F : Type u) [Field F] [NumberField F] where
  settings : Set (GeometricSetting F)
  transfers : ∀ i : ↥settings, ProperTransfers.{u,v,w,r} i.val.D
  invariant : ∀ i : ↥settings, GeometricRange → ∀ p, i.val.D.gamma p →₀ ℂ
  closed : ∀ (i : ↥settings) (e : (transfers i).reps.Index),
    i.val.auxiliary ((transfers i).aux e) ∈ settings

namespace CoefficientSystem

open GeometricRange

variable (S : CoefficientSystem.{u,v,w,r} F)

/-- The index of a smaller auxiliary problem. -/
def next (i : ↥S.settings) (e : (S.transfers i).reps.Index) : ↥S.settings :=
  ⟨_, S.closed i e⟩

/-- The hypotheses before running the coefficient recursion. -/
def Inputs : Prop :=
  ∀ i : ↥S.settings,
    (∀ k, i.val.T.LocallyFinite {p | S.invariant i k p ≠ 0}) ∧
    (∀ a : i.val.D.Γ, S.invariant i elliptic a.1 a.2 ≠ 0 →
      a ∈ i.val.D.Γell ∧ i.val.D.admissibleΓ a) ∧
    ∀ e, ((S.transfers i).aux e).BoundedPreimages

/-- The data to be constructed at an index. -/
structure Lower (i : ↥S.settings) where
  coeff : GeometricRange → (S.transfers i).Pair → ℂ
  ell : Set (S.transfers i).Pair
  finite : ∀ k p, (Function.support fun x : (S.transfers i).Fibre p => coeff k x.val.1).Finite

/-- The two coefficient families from one step of (7.1)–(7.4). -/
def families (i : ↥S.settings) (b : S.Lower i) : CoefficientFamilies i.val.D :=
  ⟨S.transfers i, S.invariant i, b.coeff, b.ell, b.finite⟩

/-- A coefficient case assembled at the given index. -/
def problem (i : ↥S.settings) (b : S.Lower i) : CoefficientCase.{u,v,w,r} F :=
  ⟨i.val.G, i.val.Z, i.val.ζ, i.val.V, i.val.T, i.val.D, S.families i b⟩

/-- The lower inputs at each index must come from the smaller families
themselves, with the elliptic values extended by zero outside admissibility. -/
def IsSolution (b : ∀ i, S.Lower i) : Prop :=
  ∀ (i : ↥S.settings) (e : (S.transfers i).reps.Index),
    (S.problem i (b i)).Uses e (S.families (S.next i e) (b (S.next i e)))

/-- Support conclusions used for summing the expansions and passing
to the next larger group. -/
def Supported (i : ↥S.settings) (b : S.Lower i) : Prop :=
  (S.families i b).EllipticInputs ∧ ∀ k,
    (S.families i b).FormSupport k ∧
    i.val.T.LocallyFinite {p | (S.families i b).residualCoordinates k p ≠ 0}

end CoefficientSystem

end Langlands.Stabilization.Geometric
