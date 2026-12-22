import Langlands.Endoscopy.Classification.LateSpeh
import Langlands.Endoscopy.Parameter.WeilConstituents
import Langlands.Correspondence.AssemblyRelation
import Langlands.Group.GL.LocalFieldTopology

/-! # The two strings of a bounded general linear block -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open Langlands.Classification Langlands.Correspondence Langlands.Weil.Local
open Parameter MeasureTheory

universe u v w i f h o

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{f} p)

/-- The actual general linear group with its full identity subgroup. -/
def matrixGroup (n : ℕ) : LocalGroup.{f} := by
  let T := F.canonicalTopologicalData
  let := T.topology
  let := T.valuativeRel
  have := T.localField
  have := T.generalLinearTopologicalGroup n
  have := T.generalLinearLocallyCompactSpace n
  have := T.generalLinearT2Space n
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F.Carrier n
  let G := Langlands.GeneralLinear n F.Carrier
  let : MeasurableSpace G := borel G
  have : BorelSpace G := ⟨rfl⟩
  exact { X := G, haar := Measure.haar, identity := ⊤ }

/-- The input for a block with prescribed L-part degree. The Deligne
factor has dimension `m+1`. -/
structure WeilRow (rank : ℕ) where
  d : ℕ
  m : ℕ
  size : (m + 1) * (d + 1) = rank
  ρ : localWeilGroup F →* ComplexGL (d+1)
  continuous : (matrixObject ρ).IsContinuous
  simple : (matrixObject ρ).IsIrreducible
  bounded : BoundedOnWeil ρ

namespace WeilRow
variable {F} {n : ℕ} (R : WeilRow F n)

def weilClass : IrreducibleWeilClass.{f,0} F R.d.succPNat := by
  refine ⟨Quotient.mk _ ⟨matrixObject R.ρ, R.continuous, R.simple⟩, ?_⟩
  change Module.finrank ℂ (Fin (R.d + 1) → ℂ) = R.d + 1
  simp

/-- First take the special quotient on the increasing segment, then center it.
The second string uses the prescribed Arthur dimension. -/
def Matches (c : SupercuspidalMap.{f,0,max f h} F) (k : ℕ)
    (D : SpehDatum.{f,h} F F.canonicalTopologicalData) : Prop :=
  let T := F.canonicalTopologicalData
  letI := T.topology
  let Δ := segmentOf F c R.weilClass R.m
  D.length = k ∧ ∃ π : SmoothRep.{0,f,max f h} ℂ (Langlands.GeneralLinear Δ.degree F.Carrier),
    T.IsSegmentHead Δ π ∧
    ∃ e : D.rank = Δ.degree,
      e ▸ D.delta = T.segmentFactor π (-(((Δ.length : ℝ) - 1) / 2))

end WeilRow

namespace PacketTable
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,f,max f h,o} K}

/-- The assigned model is the class of a quotient of the decreasing
centered string on the special representation specified by the row. -/
def GeneralLinear.FromRows (T : B.GeneralLinear) (c : SupercuspidalMap.{f,0,max f h} F)
    (R : ∀ b, WeilRow F (B.C.lDim b)) : Prop :=
  let A := F.canonicalTopologicalData
  letI := A.topology
  ∀ b, let H := T.group (B.C.dim b)
       ∃ (D : SpehDatum.{f,h} F A)
         (π : SmoothRep.{0,f,max f h} ℂ (Langlands.GeneralLinear D.degree F.Carrier))
         (e : H.X ≃ₜ* Langlands.GeneralLinear D.degree F.Carrier),
         (R b).Matches c (B.C.arthurDim b) D ∧
         IsIrreducibleQuotient D.centeredInduced.representation π.representation ∧
         Nonempty (Representation.Equiv (H.model (T.rep b)).representation
           (π.representation.comp e.toMulEquiv.toMonoidHom))

end PacketTable

/-- Existence of a general linear assignment on the given block catalogue
and the resulting positivity input on all proper presentations. -/
def BlockStringsStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{f} p)
    (e : ReciprocityCandidate F) (c : SupercuspidalMap.{f,0,max f h} F),
    SupercuspidalDeterminantCompatibility F e c →
    ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
      (B : PacketTable.{u,v,w,i,f,max f h,o} K) (R : ∀ b, WeilRow F (B.C.lDim b)),
      (∃ T : B.GeneralLinear, T.group = matrixGroup F ∧ T.FromRows F c R) ∧
      ∀ T : B.GeneralLinear, T.FromRows F c R →
        ∀ x, T.ProperSpeh.{u,v,w,i,f,max f h,o,f,h} F x

end Langlands.Endoscopy.Classification
