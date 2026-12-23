import Langlands.Endoscopy.Classification.AubertHaar
import Langlands.Endoscopy.Classification.AubertMeasures
import Langlands.BaseChange.TwistedLocalDescent.LocalHelpers
import Langlands.Analysis.Local.LeftQuotientProduct

/-! # Measured principal transfer source in the matrix model -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.Classification.PacketTable.GLComparison.SchemeModel
open PrincipalCuts SimultaneousTransfer Langlands.GroupScheme
open scoped PointInstances
universe u v w i g r o a b d l

variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : B.Transfers.{u,v,w,i,g,r,o,a}}
    {x : Key K} {s : B.Swap x} {p : ℕ} [Fact p.Prime] {E : PadicField.{b} p}
    {H : E.TopologicalData} {Y : GLComparison.{u,v,w,i,g,r,o,a,b,d} D s H}
    {F : Type l} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    {α : G ≅ G} (Z : Y.SchemeModel α)

include Z in
omit [ValuativeRel F] [IsNonarchimedeanLocalField F] [LocallyOfFiniteType G.X.hom] in
theorem involutive : Function.Involutive Y.X.θ := by
  let := H.topology
  intro y
  obtain ⟨z,rfl⟩ := Z.matrix.surjective y
  rw [← Z.twist, ← Z.twist, Z.group.involutive z]

attribute [local instance] LocalFieldTopology.generalLinear_locallyCompactSpace

instance right : Z.dg.IsMulRightInvariant := by
  let := H.topology
  let := H.valuativeRel
  let := H.localField
  let M := Langlands.GeneralLinear x.G.degree E.Carrier
  let : MeasurableSpace M := borel _
  let : BorelSpace M := ⟨rfl⟩
  let : SecondCountableTopology M := Z.matrix.symm.toHomeomorph.secondCountableTopology
  have : (Measure.haar (G := M)).IsMulRightInvariant :=
    BaseChange.TwistedLocalDescent.isMulRightInvariant_generalLinear _
  exact QuotientIntegration.isMulRightInvariant_of_continuousMulEquiv Z.matrix Measure.haar Z.dg

/-- The principal source, with a free choice of neutral Haar measures. -/
def ambient : Source α := by
  have := Z.group.reductive.isAffineHom
  exact Z.source (OrbitalMeasures.choose Z.dg α)

theorem ambient_trivial : Z.ambient.ω = 1 := rfl

variable [CharZero F] [IsAffineHom G.X.hom]

/-- Coordinates using only compatibility of the Haar measures at the packet keys. -/
def chart (h : Y.transport.SameHaar) : Y.Coordinates Z.ambient :=
  Z.coordinates (OrbitalMeasures.choose Z.dg α) h

/-- The same construction for specified neutral centralizer measures. -/
def chartOfHaar (h : Y.transport.SameHaar)
    (model : ∀ p : Regular α, RegularModel α p.val)
    (dh : ∀ p, Measure (neutralPoints (model p).i)) [∀ p, (dh p).IsHaarMeasure] :
    Y.Coordinates (Z.source (OrbitalMeasures.ofHaar Z.dg model dh)) :=
  Z.coordinates (OrbitalMeasures.ofHaar Z.dg model dh) h

end Langlands.Endoscopy.Classification.PacketTable.GLComparison.SchemeModel
