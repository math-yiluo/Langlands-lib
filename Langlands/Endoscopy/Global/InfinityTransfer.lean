import Langlands.Endoscopy.Global.CentralTransfer
import Langlands.Endoscopy.Global.TransferTransport

/-! # Operators on ordinary matching, including the archimedean block -/

noncomputable section

open Langlands.Global Langlands.Stabilization.Geometric
open scoped Classical

namespace Langlands.Endoscopy.Global

variable {F : Type} [Field F] [NumberField F]

namespace OrbitalFamily

variable (A : OrbitalFamily.{0,0,0} (Block F))

/-- A single operator on all infinite places, preserving the joint orbital kernel. -/
structure InfinityOp where
  act : A.Local none →ₗ[ℂ] A.Local none
  descends : (A.atPlace none).kernel ≤ LinearMap.ker ((A.atPlace none).classOf.comp act)

/-- Extend an archimedean action by the identity at every finite place. -/
def InfinityOp.extend {A : OrbitalFamily.{0,0,0} (Block F)} (u : A.InfinityOp) : A.TestMap A where
  op i := match i with
    | none => u.act
    | some _ => LinearMap.id
  descends i := by
    cases i with
    | none => exact u.descends
    | some p => exact (TestMap.id A).descends (some p)
  units := by
    apply Filter.eventually_cofinite.mpr
    apply (Set.finite_singleton (none : Block F)).subset
    rintro (_ | p) hi
    · exact rfl
    · exact (hi rfl).elim

end OrbitalFamily

namespace TransferData

variable {S : Setting F} {d : S.Datum} {Z : GlobalCentralTorus S.G} {R : Realization d}
  {ζ : Z.Character} {T : TransferSetup R ζ} (D : TransferData T)

abbrev SourceOp := D.ordinary.family.TestMap D.ordinary.family
abbrev TargetOp := D.stable.family.TestMap D.stable.family
abbrev SourceInfinity := D.ordinary.family.InfinityOp
abbrev TargetInfinity := D.stable.family.InfinityOp
abbrev indices := blocks D.exceptional

/-- Compatibility in classical orbital coordinates, including the discriminants. -/
structure LocalCompatibility (U : D.SourceOp) (W : D.TargetOp) : Prop where
  finite : ∀ (p : FinitePlace F) f g, D.matrix.LocalMatch (.inr p) f g →
    D.matrix.LocalMatch (.inr p) (U.op (some p) f) (W.op (some p) g)
  joint : ∀ f g, D.matrix.JointMatch f g → D.matrix.JointMatch (U.op none f) (W.op none g)

/-- The local comparison at infinity, on arbitrary joint smooth tests. -/
def InfinityCompatibility (u : D.SourceInfinity) (w : D.TargetInfinity) : Prop :=
  ∀ f g, D.matrix.JointMatch f g → D.matrix.JointMatch (u.act f) (w.act g)

theorem InfinityCompatibility.extend {D : TransferData T} {u : D.SourceInfinity}
    {w : D.TargetInfinity} (h : D.InfinityCompatibility u w) :
    D.LocalCompatibility u.extend w.extend where
  finite _ _ _ e := e
  joint := h

namespace LocalCompatibility

variable {D} {U : D.SourceOp} {W : D.TargetOp} (c : D.LocalCompatibility U W)
  (H : D.Hypotheses) {V : Finset (Place F)}

include c

theorem transports : D.matrix.family.Transports D.matrix.family U W := by
  rintro (_ | p) f g h
  · exact (D.matrix.jointMatch_iff _ _).mp (c.joint f g ((D.matrix.jointMatch_iff f g).mpr h))
  · exact (D.matrix.finiteMatch_iff p _ _).mp (c.finite p f g ((D.matrix.finiteMatch_iff p f g).mpr h))

include H

theorem atPlaces {f : T.source.At V} {g : T.target.At V} (e : IsTransferAt D V f g) :
    IsTransferAt D V (U.finite (blocks V) f) (W.finite (blocks V) g) :=
  ⟨e.1, c.transports.finite (D.inputs H) (D.inputs H) e.2⟩

theorem adelic {f : T.source.Test D.exceptional} {g : T.target.Test D.exceptional}
    (e : IsTransfer D f g) :
    IsTransfer D (U.adelic D.indices D.indices f) (W.adelic D.indices D.indices g) :=
  c.transports.adelic (D.inputs H) (D.inputs H) e

theorem transposeAt (s : D.stable.family.AtQ (blocks V) →ₗ[ℂ] ℂ)
    (x : D.ordinary.family.AtQ (blocks V)) :
    D.pullbackAt H V s (U.finiteQ (blocks V) x) =
      s (W.finiteQ (blocks V) (D.transferAt H V x)) :=
  congrArg s ((LinearMap.congr_fun
    (c.transports.intertwinesAt (D.inputs H) (D.inputs H) (blocks V)) x).symm)

theorem transpose (s : D.stable.family.Q D.indices →ₗ[ℂ] ℂ) (x : D.ordinary.family.Q D.indices) :
    D.pullback H s (U.adelicQ D.indices D.indices x) =
      s (W.adelicQ D.indices D.indices (D.transfer H x)) :=
  LinearMap.congr_fun (c.transports.transpose (D.inputs H) (D.inputs H) s) x

theorem eigenAt (s : D.stable.family.AtQ (blocks V) →ₗ[ℂ] ℂ) (r : ℂ)
    (hs : ∀ y, s (W.finiteQ (blocks V) y) = r * s y) (x : D.ordinary.family.AtQ (blocks V)) :
    D.pullbackAt H V s (U.finiteQ (blocks V) x) = r * D.pullbackAt H V s x :=
  (c.transposeAt H s x).trans (hs _)

theorem eigen (s : D.stable.family.Q D.indices →ₗ[ℂ] ℂ) (r : ℂ)
    (hs : ∀ y, s (W.adelicQ D.indices D.indices y) = r * s y) (x : D.ordinary.family.Q D.indices) :
    D.pullback H s (U.adelicQ D.indices D.indices x) = r * D.pullback H s x :=
  (c.transpose H s x).trans (hs _)

end LocalCompatibility
end TransferData
end Langlands.Endoscopy.Global
