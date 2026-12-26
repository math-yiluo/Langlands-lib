import Langlands.Endoscopy.Weighted.FacetPositionDescent

/-! # Inputs for the rational descent of a position in a geometric subsystem -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard Plancherel
open scoped CategoryTheory.MonObj RationalLie

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 100000

/-- Under the hypotheses of `FacetPositionDescentStatement`, a rational
subgroup element moves the rational translate of the position into the
enlarged apartment of the changed chart, with the character displacements
prescribed by `Chart.CarriesTo`. No tameness or Galois stability of the new
position is asserted. -/
def FacetSubgroupCarryStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {R S U : Set D.I} {k : Type r} [Field k] [Finite k]
    {N : ℕ}, WaldspurgerGood N (ringChar k) → Module.finrank ℤ D.X ≤ N →
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    {C : Chart R P} {M : Chart S P} (W : Words U) (t : Transport R k),
    C.NormalizedBy W → C.Realizes t →
  ∀ (g : GeometricLie.Points (SeparableClosure F) C.G),
    (∀ σ ∈ B.tameField.fixingSubgroup, σ • g = g) →
  ∀ (s : Transport R k), (C.rechart g).Realizes s →
  ∀ (h : S ⊆ R) (i : M.G ⟶ C.G), (C.rechart g).Restricts M h i → M.MaxApartment →
  ∀ (v : ToralPoint D ℚ) (r : ℚ), t.Admissible v r → ∀ n : rationalPoints C.G,
    (∃ a : GeometricLie.Points (SeparableClosure F) M.G,
      ∀ (d : ℚ) (X : Additive (lieKernel C.G (SeparableClosure F))),
        (C.rechart g).splitBound v d (adjoint C.G (SeparableClosure F)
          ((a ≫ i.hom.hom) * Lie.affineMap C.G (Algebra.ofId F (SeparableClosure F))
            (AffineWeil.sectionsCoeffEquiv F C.G n)) X) ↔ C.splitBound v d X) →
    ∃ (w : ToralPoint D ℚ) (m : rationalPoints M.G),
      C.CarriesTo g v w (rationalPoints.map i m * n)

/-- Under the prime bound, a position whose values on the roots of the chart
and on the restrictions of the rational characters of the chart group have
denominators prime to the residue characteristic agrees there with a position
all of whose values have such denominators. -/
def FacetTameRepresentativeStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
    {N : ℕ}, WaldspurgerGood N (ringChar k) → Module.finrank ℤ D.X ≤ N →
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B} (C : Chart R P)
    (w : ToralPoint D ℚ),
    (∀ a : R, ¬ ringChar k ∣ (w (D.datum.root a)).den) →
    (∀ χ : rationalCharacters C.G, ¬ ringChar k ∣ (w (LeviHeight.restrict C.p C.L χ)).den) →
    ∃ u : ToralPoint D ℚ, TamePoint (ringChar k) u ∧
      (∀ a : R, u (D.datum.root a) = w (D.datum.root a)) ∧
      ∀ χ : rationalCharacters C.G,
        u (LeviHeight.restrict C.p C.L χ) = w (LeviHeight.restrict C.p C.L χ)

/-- The descent of positions follows from the two inputs. -/
def FacetPositionDescentReductionStatement : Prop :=
  FacetSubgroupCarryStatement.{i,x,y,r,u} → FacetTameRepresentativeStatement.{i,x,y,r,u} →
    FacetPositionDescentStatement.{i,x,y,r,u}

end Langlands.Endoscopy.Weighted.Facet
