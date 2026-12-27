import Langlands.Endoscopy.CoTempered.InitialTransport
import Langlands.Endoscopy.CoTempered.StarTableLift
import Langlands.Representation.Aubert.General.GroupTransport

/-! # Reading table counts in a rational chart -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification SmoothRep SmoothRep.IrreducibleGrothendieckProof
open SmoothRep.FiniteLengthGrothendieckGroup Aubert.General Aubert.General.RationalPointFamily
open GeneralLinear MixedProductTensor
open scoped Classical CategoryTheory.MonObj

universe t v k i g r o u
set_option maxHeartbeats 2000000

namespace InitialChart
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,max (g+1) r,o} K} {E : Type u} [Field E] [TopologicalSpace E]
    {F : Type g} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {H H' : B.C.G} {n : ℕ}

/-- The chart carries all three subgroups to the specified table subgroups. -/
structure Match (D : LocalGroup.RationalChart F) (e : D.X ≃ₜ* (B.Y.group H).X)
    (J : Finset D.Roots) (P : TableLevi B E H H' n) : Prop where
  par : ∀ x, x ∈ parabolic D.i D.ν J ↔ e x ∈ P.P
  lev : ∀ x, x ∈ levi D.i D.ν J ↔ e x ∈ P.M
  rad : ∀ x, x ∈ unipotent D.i D.ν J ↔ e x ∈ P.U

/-- The literal pullback of the external tensor to the rational Levi. -/
def Match.datum {D : LocalGroup.RationalChart F} {e : D.X ≃ₜ* (B.Y.group H).X}
    {J : Finset D.Roots} {P : TableLevi B E H H' n} (h : Match D e J P)
    (Y : SmoothRep.{0,u,max (g+1) r} ℂ (GeneralLinear n E)) (τ : B.S.Irr H') :=
  SmoothRep.pullback (GroupTransport.subgroupEquiv e h.lev)
    (SmoothRep.pullback P.equiv (externalObj (Y,(B.Y.group H').model τ)))
end InitialChart

/-- Read both finite composition-series counts as the corresponding exact coefficients. -/
def InitialChartStatement : Prop :=
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,max (g+1) r,o} K} {E : Type u} [Field E] [TopologicalSpace E]
    {F : Type g} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {H H' : B.C.G} {n : ℕ} (D : LocalGroup.RationalChart F) (e : D.X ≃ₜ* (B.Y.group H).X)
    (hc : ∀ x, x ∈ (B.Y.group H).identity) (J : Finset D.Roots) (P : TableLevi B E H H' n)
    (h : InitialChart.Match D e J P) (Y : SmoothRep.{0,u,max (g+1) r} ℂ (GeneralLinear n E)),
    Y.IsIrreducible → Y.IsAdmissible → ∀ (τ : B.S.Irr H'),
    let C := D.system.{g,r} (D.pointMeasure e)
    let ind := inductionK0.{g,max (g+1) r} (C.h J) (C.closed J) (C.finite J).1 (C.finite J).2.1
    let jac := jacquetK0.{g,max (g+1) r} (C.h J) (C.closed J) (C.finite J).2.2.1 (C.finite J).2.2.2
    let A := h.datum Y τ
    ∃ hi : A.IsIrreducible, ∀ (π : B.S.Irr H) (m : ℕ),
      (HasJordanHolderMultiplicity (TableLevi.induced.{t,v,k,i,g,max (g+1) r,o,u} P Y τ).obj
          ((B.Y.group H).model π).obj m ↔
        (factorMap (ind (ofRepresentation A (hasFiniteLength_of_isIrreducible hi)))
          ((D.change e hc).label π).val).natAbs = m) ∧
      (P.Multiplicity ((B.Y.group H).model π) Y ((B.Y.group H').model τ) m ↔
        (factorMap (jac (D.pointClass e π)) (irreducibleIsoClass A hi)).natAbs = m)

end Langlands.Endoscopy.CoTempered
