import Langlands.Endoscopy.Classification.OutsideTensor
import Langlands.Endoscopy.Classification.PositiveInduction

/-! # Detecting full induced series in the finite complement -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open Parameter PrincipalCuts PacketTable PacketTable.PositivePresentation
open scoped Classical
set_option autoImplicit false
universe u v w i g r o b

/-- At a finite place in the extension range, every full induced model of
an inducing row is admissible and nonzero. A nonempty residual packet then
gives detecting levels for the shifted sum, even when the models are reducible. -/
def OutsideInducedStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W]
    {ℓ : ℕ} [Fact ℓ.Prime] {F : PadicField.{g} ℓ}
    {G : Index (Quadratic W)} [IsTopologicalGroup G.Weil] {ν : WeilNorm G.Weil}
    {B : PacketTable.{u,v,w,i,g,r,o} G.extension} {T : B.GeneralLinear}
    {x : G.PlusParam} {p : PositivePresentation B ν x}
    {H : Type b} [AddCommGroup H] {q : H →+ (B.P p.residual).family.Full}
    (R : B.InducingRow p.residual q) (E : T.FieldCharts F) (P : p.PositiveParabolic T)
    (h : p.ExtensionRange E),
    let L := connected (B.Y.group P.target)
    let row := packet R E P h
    ∃ a : ∀ j, (row.label j).IsAdmissible, (∀ j, Nontrivial (row.label j)) ∧
      (Nonempty (B.packet p.residual).Occ → ∀ (U : OpenSubgroup L.X) (c : ℂ), c ≠ 0 →
        L.DetectsLevel U (fun f => c * ∑ j : row.Occ, row.pairing j (R.arthur + R.arthur) *
          Character.distribution L.haar (row.label j).representation (a j) f.val))

end Langlands.Endoscopy.Classification
