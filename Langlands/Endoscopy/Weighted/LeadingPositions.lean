import Langlands.Endoscopy.Weighted.FacetAcross
import Langlands.Endoscopy.Weighted.FacetExtension
import Langlands.Endoscopy.Weighted.FacetPositionDescent
import Langlands.Endoscopy.Weighted.FacetFixer
import Langlands.Endoscopy.Weighted.LeadingAbsolute
import Langlands.Endoscopy.Weighted.LeadingSubsystem
import Langlands.Endoscopy.Weighted.PositionList

/-! # Finite localization at a toral leading element -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard Plancherel MulAction
open scoped CategoryTheory.MonObj RationalLie

universe i x y r u u'
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 100000

variable {D : BasedDatum.{i,x,y}} {R T : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}

local notation "Ω" => SeparableClosure F

/-- In the changed chart the leading lift is toral. The total vector
becomes toral after a geometric conjugation in the leading centralizer. -/
structure LeadingOrbit (C : Chart R P) (H : Chart T P) (j : H.G ⟶ C.G)
    (z x : RationalLie.Space C.G) (d : ℚ) (Z : ToralPoint D (AlgebraicClosure k)) : Prop where
  centralizer : (Lie.elementCentralizer C.G z.toMul).IsRepresentedBy j
  toral : ∃ (Z₀ X₀ : ToralPoint D B.tameField) (a : GeometricLie.Points Ω H.G),
    LeadingPair P.graded R Z₀ X₀ d Z ∧
    (GeometricLie.extend Ω C.G z).val = C.expand (B.geometricPoint Z₀, 0) ∧
    (GeometricLie.extend Ω C.G x).val = adjoint C.G Ω (a ≫ j.hom.hom)
      (C.expand (B.geometricPoint (Z₀ + X₀), 0))

/-- A position, the induced embedding of the subgroup grade, and the
full fixer in the subgroup giving the denominator of the position mass. -/
structure LeadingMove {C : Chart R P} {H : Chart T P} {t : Transport R k} {u : Transport T k}
    {v w : ToralPoint D ℚ} {d : ℚ} (f : C.Coordinates) (b : H.Coordinates)
    (j : H.G ⟶ C.G) (K : Subgroup (rationalPoints C.G)) (g : GeometricLie.Points Ω C.G)
    (n : rationalPoints C.G) (τ : u.grade w d →+ t.grade v d) : Prop where
  carries : C.CarriesTo g v w n
  grade : GradeEmbedding f b j n τ
  fixer (m : rationalPoints H.G) : n⁻¹ * rationalPoints.map j m * n ∈ K ↔ H.Fixes w m

/-- Simultaneous representatives covering the lattice support of the two
total vectors. Each representative induces a common map of Lie grades. -/
def LeadingPositionsStatement : Prop :=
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
  ∀ {H : Chart T P} {H' : Chart T Q} (l : T ⊆ R) (u : Transport T k), s.Restricts u l →
  ∀ (a : H.G ⟶ C.G) (a' : H'.G ⟶ E.G),
    (C.rechart (g ≫ i.hom.hom)).Restricts H l a →
    (E.rechart (g' ≫ j.hom.hom)).Restricts H' l a' →
    H.MaxApartment → H'.MaxApartment → H.Realizes u → H'.Realizes u →
  ∀ (v : ToralPoint D ℚ) (d : ℚ) (Z : ToralPoint D (AlgebraicClosure k)),
    t.Admissible v d → T = remainingRoots R Z →
  ∀ (z x : RationalLie.Space C.G) (z' x' : RationalLie.Space E.G),
    LeadingOrbit (C.rechart (g ≫ i.hom.hom)) H a z x d Z →
    LeadingOrbit (E.rechart (g' ≫ j.hom.hom)) H' a' z' x' d Z →
  ∀ (f : C.Coordinates) (b : H.Coordinates) (f' : E.Coordinates) (b' : H'.Coordinates)
    (J : Residual t v) (K : Compact f J) (K' : Compact f' J), K.Full → K'.Full →
    ∃ (m : ℕ) (p : Fin m → rationalPoints C.G) (q : Fin m → rationalPoints E.G)
      (w : Fin m → ToralPoint D ℚ) (τ : ∀ e, u.grade (w e) d →+ t.grade v d),
      PositionList (rationalPoints.map a) K.K {n | n⁻¹ • x ∈ f.lattice v d} p ∧
      PositionList (rationalPoints.map a') K'.K {n | n⁻¹ • x' ∈ f'.lattice v d} q ∧
      ∀ e, s.Admissible (w e) d ∧
        LeadingMove f b a K.K (g ≫ i.hom.hom) (p e) (τ e) ∧
        LeadingMove f' b' a' K'.K (g' ≫ j.hom.hom) (q e) (τ e)

end Langlands.Endoscopy.Weighted.Facet
