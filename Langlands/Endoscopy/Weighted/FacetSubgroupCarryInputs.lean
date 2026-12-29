import Langlands.Endoscopy.Weighted.FacetPositionDescentInputs

/-! # The apartment input for the subgroup carry -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard Plancherel
open scoped CategoryTheory.MonObj RationalLie

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 100000

/-- Under the hypotheses of `FacetSubgroupCarryStatement`, a rational
subgroup element moves the rational translate of the position into the
enlarged apartment of the changed chart. The absolute Lie filtration at the
position in the original chart is carried to the filtration at some position
of the changed chart. No condition on rational character heights is
asserted. -/
def FacetSubgroupApartmentStatement : Prop :=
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
      ∀ (d : ℚ) (X : Additive (lieKernel C.G (SeparableClosure F))),
        (C.rechart g).splitBound w d (adjoint C.G (SeparableClosure F)
          (Lie.affineMap C.G (Algebra.ofId F (SeparableClosure F))
            (AffineWeil.sectionsCoeffEquiv F C.G (rationalPoints.map i m * n))) X) ↔
          C.splitBound v d X

/-- The subgroup carry follows from the apartment input. -/
def FacetSubgroupCarryReductionStatement : Prop :=
  FacetSubgroupApartmentStatement.{i,x,y,r,u} → FacetSubgroupCarryStatement.{i,x,y,r,u}

end Langlands.Endoscopy.Weighted.Facet
