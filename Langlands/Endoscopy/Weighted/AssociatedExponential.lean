import Langlands.Endoscopy.Weighted.AssociatedCocharacterData

/-!
# Exponentials and cocharacters from opposite additive subgroups

These statements separate the geometric ingredients of a construction of
associated-cocharacter data using a Lie algebra triple.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj Langlands.GroupScheme.Lie.FieldLie

namespace Langlands.Endoscopy.Weighted.GradedNilpotent

section Curves

variable {K : Type u} [Field K] {H : GroupScheme (Spec (CommRingCat.of K))}

/-- A curve on field points given by a point over the polynomial algebra. -/
def IsPolynomialCurve (f : K → Lie.AffinePoints H K) : Prop :=
  ∃ q : Lie.AffinePoints H (Polynomial K), ∀ a : K,
    Lie.affineMap H (Polynomial.aeval a) q = f a

/-- A polynomial curve respecting the additive group law. -/
def IsAdditiveCurve (f : K → Lie.AffinePoints H K) : Prop :=
  IsPolynomialCurve f ∧ ∀ a b, f (a + b) = f a * f b

/-- An additive curve whose adjoint action is the truncated exponential. -/
def IsAdjointExponential [IsAffineHom H.X.hom] (X : Additive (lieKernel H K))
    (f : K → Lie.AffinePoints H K) : Prop :=
  IsAdditiveCurve f ∧ ∀ a : K,
    adjoint H K (f a) = ∑ i ∈ Finset.range (ringChar K),
      (a ^ i / (i.factorial : K)) • (LieAlgebra.ad K _ X) ^ i

/-- The word corresponding to the antidiagonal matrix with upper entry `t`. -/
def weylWord (f g : K → Lie.AffinePoints H K) (t : Kˣ) : Lie.AffinePoints H K :=
  f t * g (-(t : K)⁻¹) * f t

/-- Evaluation of a cocharacter on a field unit. -/
def cocharacterValue (φ : (Gm (Spec (CommRingCat.of K))).toGrp ⟶ H)
    (t : Kˣ) : Lie.AffinePoints H K :=
  (Gm.affinePointsEquiv (Spec.algebraMap K K)).symm t ≫ φ.hom.hom

/-- The diagonal word, its action on the first curve and inversion by the Weyl element. -/
def IsWeylWordCocharacter (f g : K → Lie.AffinePoints H K)
    (φ : (Gm (Spec (CommRingCat.of K))).toGrp ⟶ H) : Prop :=
  IsAdditiveCurve f ∧ IsAdditiveCurve g ∧ ∀ t : Kˣ,
    cocharacterValue φ t = weylWord f g t * (weylWord f g 1)⁻¹ ∧
    (∀ a : K, cocharacterValue φ t * f a * (cocharacterValue φ t)⁻¹ =
      f ((t : K) ^ 2 * a)) ∧
    weylWord f g 1 * cocharacterValue φ t * (weylWord f g 1)⁻¹ =
      (cocharacterValue φ t)⁻¹

end Curves

/-- Contraction of an eigenvector of an inner derivation with eigenvalue two. -/
def EigenvectorContractionStatement : Prop :=
  ∀ (K : Type u) [Field K] [IsAlgClosed K] (H : GroupScheme (Spec (CommRingCat.of K)))
    [IsAffineHom H.X.hom], IsConnectedReductive H →
    ∀ N : ℕ, WaldspurgerGood N (ringChar K) → 3 < ringChar K →
    splitRank H ≤ (N : ℕ∞) →
    ∀ D X : Additive (lieKernel H K), ⁅D, X⁆ = (2 : K) • X →
      ∃ ν : (Gm (Spec (CommRingCat.of K))).toGrp ⟶ H,
        X ∈ Geometry.Building.cocharacterPositiveLie ν

/-- Existence of additive curves with prescribed adjoint action on contracted vectors. -/
def AdjointExponentialExistenceStatement : Prop :=
  ∀ (K : Type u) [Field K] [IsAlgClosed K] (H : GroupScheme (Spec (CommRingCat.of K)))
    [IsAffineHom H.X.hom], IsConnectedReductive H →
    ∀ N : ℕ, WaldspurgerGood N (ringChar K) → 3 < ringChar K →
    splitRank H ≤ (N : ℕ∞) →
    ∀ X : Additive (lieKernel H K),
      (∃ ν : (Gm (Spec (CommRingCat.of K))).toGrp ⟶ H,
        X ∈ Geometry.Building.cocharacterPositiveLie ν) →
      ∃ f : K → Lie.AffinePoints H K, IsAdjointExponential X f

/-- Rigidity of a polynomial curve with prescribed adjoint action and initial point. -/
def RegularCurveAdRigidityStatement : Prop :=
  ∀ (K : Type u) [Field K] [IsAlgClosed K] (H : GroupScheme (Spec (CommRingCat.of K)))
    [IsAffineHom H.X.hom], IsConnectedReductive H → 3 < ringChar K →
    ∀ f g : K → Lie.AffinePoints H K, IsPolynomialCurve f → IsPolynomialCurve g →
    f 0 = g 0 → (∀ a, adjoint H K (f a) = adjoint H K (g a)) → f = g

/-- Parabolic comparison for diagonal words with the same first curve. -/
def WordParabolicComparisonStatement : Prop :=
  ∀ (K : Type u) [Field K] [IsAlgClosed K] (H : GroupScheme (Spec (CommRingCat.of K)))
    [IsAffineHom H.X.hom], IsConnectedReductive H →
    ∀ (f g g' : K → Lie.AffinePoints H K)
      (φ ψ : (Gm (Spec (CommRingCat.of K))).toGrp ⟶ H),
      IsWeylWordCocharacter f g φ → IsWeylWordCocharacter f g' ψ →
      ∃ h ∈ (Dynamic.parabolic φ).carrier (Over.mk (𝟙 (Spec (CommRingCat.of K)))),
        ψ = φ ≫ (H.innerIso h).hom

/-- The four geometric inputs for the construction from a Lie algebra triple. -/
def AssociatedExponentialStatement : Prop :=
  EigenvectorContractionStatement.{u} ∧ AdjointExponentialExistenceStatement.{u} ∧
    RegularCurveAdRigidityStatement.{u} ∧ WordParabolicComparisonStatement.{u}

end Langlands.Endoscopy.Weighted.GradedNilpotent
