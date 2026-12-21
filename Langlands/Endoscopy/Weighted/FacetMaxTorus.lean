import Langlands.Endoscopy.Weighted.FacetRechart

/-! # Simultaneous change to tori containing maximal split tori -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard Plancherel
open scoped CategoryTheory.MonObj RationalLie

universe i x y r u u'
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 100000

/-- Starting with matched tame charts, paired conjugators take their tori
into maximal split apartments. Their inverses are paired in the new charts. -/
def FacetMaxTorusStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
    {N : ℕ}, WaldspurgerGood N (ringChar k) → Module.finrank ℤ D.X ≤ N →
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {L : Type u'} [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    {A' : FieldFrame k L} {B' : TameFrame A'} {Q : TameGrading B'}
    {C : Chart R P} {E : Chart R Q}
    {U : Set D.I} (W : Words U) (t : Transport R k),
    C.NormalizedBy W → E.NormalizedBy W → C.Realizes t → E.Realizes t →
    ∃ (g : GeometricLie.Points (SeparableClosure F) C.G)
      (g' : GeometricLie.Points (SeparableClosure L) E.G) (s : Transport R k),
      C.PairedTransporters E g g' ∧
      (C.rechart g).MaxApartment ∧ (E.rechart g').MaxApartment ∧
      (C.rechart g).Realizes s ∧ (E.rechart g').Realizes s ∧
      (C.rechart g).PairedTransporters (E.rechart g') g⁻¹ g'⁻¹

end Langlands.Endoscopy.Weighted.Facet
