import Langlands.Endoscopy.Weighted.FacetRechart

/-! # Composing paired transporters -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard
open scoped CategoryTheory.MonObj RationalLie

universe i x y r u u'
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 100000

/-- A second change of torus, paired in the recharted charts, composes with
the first one to paired transporters from the original charts, under the prime
and rank bound. -/
def PairedTransportersMulStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {S : Set D.I} {k : Type r} [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {L : Type u'} [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    {A' : FieldFrame k L} {B' : TameFrame A'} {Q : TameGrading B'}
    {C : Chart S P} {E : Chart S Q} {N : ℕ},
    WaldspurgerGood N (ringChar k) → Module.finrank ℤ D.X ≤ N →
  ∀ (g h : GeometricLie.Points (SeparableClosure F) C.G)
    (g' h' : GeometricLie.Points (SeparableClosure L) E.G),
    C.PairedTransporters E g g' → (C.rechart g).PairedTransporters (E.rechart g') h h' →
    C.PairedTransporters E (h * g) (h' * g')

end Langlands.Endoscopy.Weighted.Facet
