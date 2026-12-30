import Langlands.Endoscopy.Classification.OutsidePrincipal
import Langlands.Endoscopy.Classification.OutsideInduced
import Langlands.Endoscopy.Classification.InductionCoordinates

/-! # Shifted transfer values on the inducing Levi -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open Parameter PrincipalCuts PacketTable PacketTable.PositivePresentation MeasureTheory HarmonicAnalysis
open scoped Classical
set_option autoImplicit false
universe u v w i g r o b a

namespace PacketTable.PositivePresentation
variable {W : Type u} [Group W] [TopologicalSpace W]
    {ℓ : ℕ} [Fact ℓ.Prime] {F : PadicField.{g} ℓ}
    {G : Index (Quadratic W)} [IsTopologicalGroup G.Weil] {ν : WeilNorm G.Weil}
    {B : PacketTable.{u,v,w,i,g,r,o} G.extension} {T : B.GeneralLinear}
    {x : G.PlusParam} (p : PositivePresentation B ν x)

abbrev linearGroup (T : B.GeneralLinear) := ∀ k, (T.group (p.gl k).dim).X

abbrev linearRep (E : T.FieldCharts F) :=
  FiniteTensor.external fun k => ((p.gl k).inducing E).representation

variable {p} {H : Type b} [AddCommGroup H] {q : H →+ (B.P p.residual).family.Full}
    (R : B.InducingRow p.residual q) (E : T.FieldCharts F) (P : p.PositiveParabolic T)

/-- Character restriction in each fibre, using the actual index of the
identity subgroup, including when the residual degree is zero. -/
def ReadsResidual (t : (B.group p.residual).IdentityTest) : Prop :=
  ∀ j, ∑ k : {k : (B.packet p.residual).Occ // R.res k = j},
      (B.group p.residual).theta ((B.packet p.residual).label k.val) t.val =
    (B.pointIndex (B.P p.residual).group : ℂ) *
      (R.member j).trace (restrict (B.group p.residual) t.val)

variable [NonarchimedeanGroup (connected (B.Y.group P.target)).X]
    [SecondCountableTopology (connected (B.Y.group P.target)).X]
    [SecondCountableTopology (connected (B.group p.residual)).X]
    [∀ k, SecondCountableTopology (T.group (p.gl k).dim).X]

/-- On a test, decompose the ordinary constant term and match the bounded
residual tests at the Arthur component. The general linear factor is the
actual external tensor of the positive block inductions. -/
def LeviValue (D : B.Transfers.{u,v,w,i,g,r,o,a}) {dg : Measure (p.linearGroup T)} [dg.IsHaarMeasure]
    (C : P.P.Coordinates (dg.prod (connected (B.group p.residual)).haar))
    (ha : IsAdmissible (p.linearRep E))
    (f : (connected (B.Y.group P.target)).IdentityTest) (z : ℂ) : Prop :=
  let y := p.residual
  ∃ (n : ℕ) (u : Fin n → SchwartzBruhat (p.linearGroup T))
    (t : Fin n → (B.group y).IdentityTest) (d : Fin n → ℂ),
    (∀ m, C.constant f.val m = ∑ k, u k m.1 * restrict (B.group y) (t k).val m.2) ∧
    (∀ k, ReadsResidual R (t k) ∧
      D.TransferValue y ((B.P y).family.centralRelations.mkQ (B.P y).sArthur) (t k) (d k)) ∧
    z = ∑ k, Character.distribution dg (p.linearRep E) ha (u k) * d k

end PacketTable.PositivePresentation

/-- The shifted transfer on the inducing group computes the entire full
induction sum. Principal coverage at the residual key suffices for level
detection on the connected target. -/
def OutsideDescentStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W]
    {ℓ : ℕ} [Fact ℓ.Prime] {F : PadicField.{g} ℓ}
    {G : Index (Quadratic W)} [IsTopologicalGroup G.Weil] {ν : WeilNorm G.Weil}
    {B : PacketTable.{u,v,w,i,g,r,o} G.extension} {T : B.GeneralLinear}
    {x : G.PlusParam} {p : PositivePresentation B ν x}
    {H : Type b} [AddCommGroup H] {q : H →+ (B.P p.residual).family.Full}
    (R : B.InducingRow p.residual q) (E : T.FieldCharts F) (P : p.PositiveParabolic T)
    (_h : p.ExtensionRange E) [NonarchimedeanGroup (connected (B.Y.group P.target)).X]
    [SecondCountableTopology (connected (B.Y.group P.target)).X]
    [SecondCountableTopology (connected (B.group p.residual)).X]
    [∀ k, SecondCountableTopology (T.group (p.gl k).dim).X]
    (D : B.Transfers.{u,v,w,i,g,r,o,a}) {dg : Measure (p.linearGroup T)} [dg.IsHaarMeasure]
    (C : P.P.Coordinates (dg.prod (connected (B.group p.residual)).haar)),
    D.PrincipalCoverage p.residual → D.PointECR1 p.residual → D.PointECR2 p.residual →
    let L := connected (B.Y.group P.target)
    ∃ (ha : IsAdmissible (p.linearRep E)) (a : ∀ j, (full R E P j).IsAdmissible),
      (∀ f z, LeviValue R E P D C ha f z → z = L.finiteSum (full R E P) a f) ∧
      ∀ (U : OpenSubgroup L.X) (Z : L.IdentityTest → ℂ) (c : ℂ), c ≠ 0 →
        (∀ K : OpenSubgroup L.X, ∀ (hc : IsCompact (K : Set L.X)) (hi : K ≤ L.identity),
          K ≤ U → let f := L.levelTest K hc hi
                  ∃ z, LeviValue R E P D C ha f z ∧ Z f = c * z) → L.DetectsLevel U Z

end Langlands.Endoscopy.Classification
