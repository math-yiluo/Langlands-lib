import Langlands.Stabilization.Geometric.OrdinaryRestriction
import Langlands.Stabilization.Geometric.RealizedTransfers

/-! # Matching the units for the ordinary restriction -/

noncomputable section

open Langlands.Global Langlands.Endoscopy.Global Langlands.RestrictedTensor
open scoped Classical

universe u

namespace Langlands.Stabilization

open Langlands.Stabilization.Geometric GeometricRange Descent.GeometricCoefficients

namespace Geometric.RealizedTransfer

variable {F : Type} [Field F] [NumberField F] {L : Setting F} {Z : GlobalCentralTorus L.G}
    {ζ : Z.Character} {W : Finset (Place F)} {T : GeometricTests ζ W}
    {D : DistributionBasis ζ W T} {c : ProperClass L W} (R : RealizedTransfer D c)
    {V : Finset (Place F)} (h : V ⊆ W)

/-- A matching pair at the original blocks, extended with locally matching
tests on the added blocks. The target is specified up to its stable kernel. -/
def WithUnits (t : T.space) (g : R.tests.space) : Prop :=
  ∃ (x : R.setup.source.At V) (y : R.setup.target.At V)
    (a : ∀ i, R.setup.source.Local i) (b : ∀ i, R.setup.target.Local i),
    R.data.matrix.family.MatchesAt (blocks V) x y ∧
    (∀ i ∈ blocks W, i ∉ blocks V → R.data.matrix.family.MatchesLocal i (a i) (b i)) ∧
    R.src (transition a (blocks_mono h) x) = t ∧
    g - R.tgt (transition b (blocks_mono h) y) ∈ R.basis.stablyNull

/-- For a newly occurring datum a single added place with zero transfer
of the local unit suffices. -/
def WithZero (t : T.space) : Prop :=
  ∃ (x : R.setup.source.At V) (a : ∀ i, R.setup.source.Local i),
    R.src (transition a (blocks_mono h) x) = t ∧
    ∃ i ∈ blocks W, i ∉ blocks V ∧ R.data.matrix.family.MatchesLocal i (a i) 0

end Geometric.RealizedTransfer

namespace Geometric.AuxiliaryTransfer

/-- Use the simultaneous transfer coordinates of a realized entry for
the two kinds of auxiliary extension. -/
inductive UnitLift {F : Type} [Field F] [NumberField F] {V W : Finset (Place F)}
    (h : V ⊆ W) : {G : GlobalKGroup F} → {Z : GlobalCentralTorus G} → {ζ : Z.Character} →
    {T : GeometricTests ζ W} → {D : DistributionBasis ζ W T} →
    (E : AuxiliaryTransfer D) → T.space → E.tests.space → Prop where
  | old {L : Setting F} {Z : GlobalCentralTorus L.G} {ζ : Z.Character}
      {T : GeometricTests ζ W} {D : DistributionBasis ζ W T}
      (R : RealizedTransfers (S := L) D) (e : ProperClass L W) {t : T.space}
      {g : (R.entry e).tests.space} (H : (R.entry e).WithUnits h t g) :
      UnitLift h (R.proper.aux e) t g
  | newDatum {L : Setting F} {Z : GlobalCentralTorus L.G} {ζ : Z.Character}
      {T : GeometricTests ζ W} {D : DistributionBasis ζ W T}
      (R : RealizedTransfers (S := L) D) (e : ProperClass L W) {t : T.space}
      (H : (R.entry e).WithZero h t) : UnitLift h (R.proper.aux e) t 0

end Geometric.AuxiliaryTransfer

namespace Descent.GeometricCoefficients.System

variable {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}
    (S : System.{u} F V) (i : S.Inner)

/-- Invariant expansion and smaller-group inputs of `OrdinaryRestriction`
with local matching conditions in place of the two enlarged transfer conclusions. -/
structure RestrictionFromUnits (O : (S.input i.val).Class)
    (A : CoefficientCase.{0,0,0,0} F) (P : Finset (A.ζ.Part A.V))
    (f : (S.input i.val).ordinary.Q) (t : A.T.space) where
  sub : V ⊆ A.V
  invariant : (S.input i.val).invariant O f = ∑ p ∈ P, (A.C.invariantBlocks orbital p).val t
  σ : (S.family i.val).J ↪ A.C.proper.reps.Index
  weight : ∀ j, Coefficient.mwCoefficient ((S.family i.val).term j).globalData =
    (A.C.proper.aux (σ j)).weight
  extend : ∀ j, (S.input (S.child i.val j).val).ordinary.Q →ₗ[ℂ]
    (A.C.proper.aux (σ j)).tests.space
  lower : ∀ j g, ((S.family i.val).term j).unionSum (S.SA (S.child i.val j)) O g =
    ∑ p ∈ P, ∑ x ∈ (A.C.lowerFibre orbital p).support,
      A.C.lowerFibre orbital p x * A.auxiliaryAt (σ j) (extend j g) x.val.1
  old : ∀ j, AuxiliaryTransfer.UnitLift sub (A.C.proper.aux (σ j)) t
    (extend j (S.lowerTest i j f))
  newDatum : ∀ e, e ∉ Set.range σ → AuxiliaryTransfer.UnitLift sub (A.C.proper.aux e) t 0

end Descent.GeometricCoefficients.System

/-- Deduce matching of the auxiliary extensions and ramified vanishing
in the restriction of the geometric expansion. -/
def MWUnitTransferStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}
    (S : System.{u} F V) (A : CoefficientCase.{0,0,0,0} F), A.C.proper.Matches →
    ∀ (P : Finset (A.ζ.Part A.V)) (i : S.Inner) (O : (S.input i.val).Class)
      (f : (S.input i.val).ordinary.Q) (t : A.T.space),
      S.RestrictionFromUnits i O A P f t → Nonempty (S.OrdinaryRestriction i O A P f t)

end Langlands.Stabilization
