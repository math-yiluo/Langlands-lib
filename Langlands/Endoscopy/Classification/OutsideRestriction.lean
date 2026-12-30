import Langlands.Endoscopy.Classification.OutsideDescent

/-! # Restriction on the residual slices of a constant term -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open Parameter PrincipalCuts PacketTable PacketTable.PositivePresentation MeasureTheory HarmonicAnalysis
open scoped Classical
set_option autoImplicit false
universe u v w i g r o b a

/-- Lift a test from the identity subgroup with the restricted Haar measure. -/
def LocalGroup.zeroTest (L : LocalGroup.{g}) (f : SchwartzBruhat (connected L).X) :
    L.IdentityTest :=
  ⟨SchwartzBruhat.extendZero L.identity.isOpen f,
    fun _ hx => SchwartzBruhat.extendZero_apply_of_not_mem _ _ hx⟩

namespace PacketTable.PositivePresentation
variable {W : Type u} [Group W] [TopologicalSpace W]
    {G : Index (Quadratic W)} [IsTopologicalGroup G.Weil] {ν : WeilNorm G.Weil}
    {B : PacketTable.{u,v,w,i,g,r,o} G.extension}
    {x : G.PlusParam} {p : PositivePresentation B ν x}
    {H : Type b} [AddCommGroup H] {q : H →+ (B.P p.residual).family.Full}

/-- Restriction is needed only on the residual tests fixed by the chosen action. -/
def ReadsFixed (R : B.InducingRow p.residual q)
    (c : (connected (B.group p.residual)).X → (connected (B.group p.residual)).X) : Prop :=
  ∀ t : SchwartzBruhat (connected (B.group p.residual)).X, (∀ y, t (c y) = t y) →
    ReadsResidual R ((B.group p.residual).zeroTest t)

end PacketTable.PositivePresentation

/-- Use whole rows or positive-degree even orthogonal fibres. Invariant
constant terms then have Levi values from bounded residual transfer. -/
def OutsideRestrictionStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W]
    {G : Index (Quadratic W)} [IsTopologicalGroup G.Weil] {ν : WeilNorm G.Weil}
    {B : PacketTable.{u,v,w,i,g,r,o} G.extension}
    {x : G.PlusParam} (p : PositivePresentation B ν x)
    {H : Type b} [AddCommGroup H] (q : H →+ (B.P p.residual).family.Full)
    (hq : Generic.PresentsConnected (B.P p.residual) q),
    let L := B.group p.residual
    (∀ h : ∀ z, z ∈ L.identity, ReadsFixed (p := p) (InducingRow.wholeRow h hq) id) ∧
    (B.C.kind (B.P p.residual).group = .evenO → 0 < p.residual.G.degree →
      L.haar.Regular → B.EvenAction p.residual →
      ∃ R : B.InducingRow p.residual q, ∀ D : L.Reflection, ReadsFixed (p := p) R D.c) ∧
    ∀ {ℓ : ℕ} [Fact ℓ.Prime] {F : PadicField.{g} ℓ} {T : B.GeneralLinear}
      (R : B.InducingRow p.residual q) (E : T.FieldCharts F) (P : p.PositiveParabolic T)
      [NonarchimedeanGroup (connected (B.Y.group P.target)).X]
      [SecondCountableTopology (connected (B.Y.group P.target)).X]
      [SecondCountableTopology (connected L).X]
      [∀ k, SecondCountableTopology (T.group (p.gl k).dim).X]
      (D : B.Transfers.{u,v,w,i,g,r,o,a}) {dg : Measure (p.linearGroup T)} [dg.IsHaarMeasure]
      (C : P.P.Coordinates (dg.prod (connected L).haar))
      (ha : IsAdmissible (p.linearRep E)) (c : (connected L).X → (connected L).X),
      ReadsFixed (p := p) R c →
      (∀ t : SchwartzBruhat (connected L).X, (∀ y, t (c y) = t y) →
        ∃ d, D.TensorValue p.residual (B.P p.residual).sArthur (L.zeroTest t) d) →
      ∀ f : (connected (B.Y.group P.target)).IdentityTest,
        (∀ m y, C.constant f.val (m, c y) = C.constant f.val (m, y)) →
        ∃ z, LeviValue R E P D C ha f z

end Langlands.Endoscopy.Classification
