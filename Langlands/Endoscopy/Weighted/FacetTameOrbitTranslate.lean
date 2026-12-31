import Langlands.Endoscopy.Weighted.FacetToralApartment

/-! # Tame representatives for geometric translates of split filtrations -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard Plancherel
open scoped CategoryTheory.MonObj RationalLie GeometricLie

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 100000

/-- A geometric translate admitting a tame presentation can be represented by a
tame group point after changing the rational point of the apartment. -/
def FacetTameOrbitTranslateStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {S U : Set D.I} {k : Type r} [Field k] [Finite k]
    {N : ℕ}, WaldspurgerGood N (ringChar k) → Module.finrank ℤ D.X ≤ N →
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    {M : Chart S P} {W : Words U} {t : Transport S k},
    M.NormalizedBy W → M.Realizes t →
  ∀ (v : ToralPoint D ℚ),
  ∀ (a : GeometricLie.Points (SeparableClosure F) M.G),
    let L := fun (d : ℚ) (Y : Additive (lieKernel M.G (SeparableClosure F))) =>
      M.splitBound v d (adjoint M.G (SeparableClosure F) a Y)
    M.HasTamePresentation L →
    ∃ (g : GeometricLie.Points (SeparableClosure F) M.G) (w : ToralPoint D ℚ),
      (∀ σ ∈ B.tameField.fixingSubgroup, σ • g = g) ∧
      ∀ d Y, L d Y ↔ M.splitBound w d (adjoint M.G (SeparableClosure F) g Y)

end Langlands.Endoscopy.Weighted.Facet
