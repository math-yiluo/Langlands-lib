import Langlands.Endoscopy.Weighted.FacetRechart
import Langlands.Endoscopy.Weighted.FacetFixed
import Langlands.Endoscopy.Weighted.LeadingTest

/-! # Rational moves between two geometric charts -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard Plancherel
open scoped CategoryTheory.MonObj RationalLie

universe i x y r u u'
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 100000

/-- A rational move from one chart to the other in the first field gives
moves in both fields with the same pullback on the specified grade. -/
def FacetAcrossStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {R S : Set D.I} {k : Type r} [Field k] [Finite k]
    {N : ℕ}, WaldspurgerGood N (ringChar k) → Module.finrank ℤ D.X ≤ N →
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {L : Type u'} [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    {A' : FieldFrame k L} {B' : TameFrame A'} {Q : TameGrading B'}
    {C : Chart R P} {E : Chart R Q}
    {U : Set D.I} (W : Words U) (t : Transport R k),
    C.NormalizedBy W → E.NormalizedBy W → C.Realizes t → E.Realizes t →
  ∀ {M : Chart S P} {M' : Chart S Q} (h : S ⊆ R) (i : M.G ⟶ C.G) (j : M'.G ⟶ E.G),
    C.Restricts M h i → E.Restricts M' h j →
  ∀ (g : GeometricLie.Points (SeparableClosure F) M.G)
    (g' : GeometricLie.Points (SeparableClosure L) M'.G), M.PairedTransporters M' g g' →
  ∀ (s : Transport R k), (C.rechart (g ≫ i.hom.hom)).Realizes s →
    (E.rechart (g' ≫ j.hom.hom)).Realizes s →
  ∀ (f : C.Coordinates) (b : E.Coordinates)
    (f' : (C.rechart (g ≫ i.hom.hom)).Coordinates)
    (b' : (E.rechart (g' ≫ j.hom.hom)).Coordinates)
    (v w : ToralPoint D ℚ) (d : ℚ), t.Admissible v d → s.Admissible w d →
    (∃ n, C.CarriesTo (g ≫ i.hom.hom) v w n) →
    ∃ (τ : s.grade w d ≃+ t.grade v d) (n : rationalPoints C.G) (n' : rationalPoints E.G),
      C.CarriesTo (g ≫ i.hom.hom) v w n ∧ E.CarriesTo (g' ≫ j.hom.hom) v w n' ∧
      GradeEmbedding f f' (𝟙 C.G) n τ.toAddMonoidHom ∧
      GradeEmbedding b b' (𝟙 E.G) n' τ.toAddMonoidHom

end Langlands.Endoscopy.Weighted.Facet
