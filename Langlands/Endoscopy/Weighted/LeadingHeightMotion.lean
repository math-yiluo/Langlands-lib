import Langlands.Endoscopy.Weighted.FacetAcross
import Langlands.Endoscopy.Weighted.FacetExtension
import Langlands.Endoscopy.Weighted.FacetPositionDescent
import Langlands.Endoscopy.Weighted.FacetHeight

/-! # Separating the Levi translation after moving a centralizer position -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard Plancherel MulAction
open scoped CategoryTheory.MonObj RationalLie

universe i x y r u u' b
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 100000

variable {D : BasedDatum.{i,x,y}} {R S : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}

/-- Factor an ambient element through the Levi and a move inside the
original apartment. The Levi height is measured from a fixed origin. -/
def HeightMotion {C : Chart R P} {M : Chart S P} (i : M.G ⟶ C.G)
    {V : Type b} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {t : Transport R k} {e : V ≃ₗ[ℝ] RealCocharacters D}
    (l₀ : rationalPoints M.G) (z : rationalPoints C.G) (v v' : ToralPoint D ℚ)
    (c : t.flat e S) (b₀ : t.flat e R) : Prop :=
  ∃ (l : rationalPoints M.G) (y : rationalPoints C.G),
    z = rationalPoints.map i l * y ∧ C.Carries v v' y ∧
    valuationHeight M.G l - valuationHeight M.G l₀ = M.eval t e c ∧
    valuationHeight C.G y = C.eval t e b₀

/-- For every pair of moves to a common centralizer position, factor the
translated ambient representatives with common heights after one fixed
translation of the Levi heights in each field. -/
def LeadingHeightMotionStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {R S T : Set D.I} {k : Type r} [Field k] [Finite k]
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
    C.MaxApartment → E.MaxApartment → M.MaxApartment → M'.MaxApartment →
  ∀ {H : Chart T P} {H' : Chart T Q} (l : T ⊆ R) (u : Transport T k), s.Restricts u l →
  ∀ (a : H.G ⟶ C.G) (a' : H'.G ⟶ E.G),
    (C.rechart (g ≫ i.hom.hom)).Restricts H l a →
    (E.rechart (g' ≫ j.hom.hom)).Restricts H' l a' →
    H.MaxApartment → H'.MaxApartment → H.Realizes u → H'.Realizes u →
  ∀ {V : Type b} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (e : V ≃ₗ[ℝ] RealCocharacters D), t.Invariant e →
  ∀ (v w : ToralPoint D ℚ) (d : ℚ), t.Admissible v d → s.Admissible w d →
  ∀ (n : rationalPoints C.G) (n' : rationalPoints E.G),
    C.CarriesTo (g ≫ i.hom.hom) v w n → E.CarriesTo (g' ≫ j.hom.hom) v w n' →
    ∃ (l₀ : rationalPoints M.G) (l₀' : rationalPoints M'.G),
    ∀ (w' : ToralPoint D ℚ), u.Admissible w' d →
    ∀ (m : rationalPoints H.G) (m' : rationalPoints H'.G),
      H.Carries w w' m → H'.Carries w w' m' →
      ∃ (v' : ToralPoint D ℚ) (c : t.flat e S) (b₀ : t.flat e R), t.Admissible v' d ∧
        HeightMotion (C := C) (M := M) i l₀ (rationalPoints.map a m * n) v v' c b₀ ∧
        HeightMotion (C := E) (M := M') j l₀' (rationalPoints.map a' m' * n') v v' c b₀

end Langlands.Endoscopy.Weighted.Facet
