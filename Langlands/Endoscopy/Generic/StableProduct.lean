import Langlands.Endoscopy.Generic.ProductOrbital

/-! # Stable orbital distributions in product Lie coordinates -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open HarmonicAnalysis LieKernel MulAction Hecke.TestFunction
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie LieKernel.Instances

universe u

/-- Lie product coordinates for a stable class. The rational orbit and stable
class identifications concern the points, independently of orbital integration. -/
structure ClassProduct {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (K : Type u) [Field K] [Algebra F K]
    {H L R : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom H.X.hom] [IsAffineHom L.X.hom] [IsAffineHom R.X.hom]
    [LocallyOfFiniteType H.X.hom] [LocallyOfFiniteType L.X.hom] [LocallyOfFiniteType R.X.hom]
    {ψ : UnitaryAdditiveCharacter F} (Q : Kernel H ψ) (A : Kernel L ψ) (B : Kernel R ψ)
    (e : Space H ≃L[F] (Space L × Space R)) (y : Space H) : Prop where
  bracket : ∀ x z, e ⁅x, z⁆ = (⁅(e x).1, (e z).1⁆, ⁅(e x).2, (e z).2⁆)
  geometric : ∀ x, x ∈ LieKernel.stable H K y ↔
    (e x).1 ∈ LieKernel.stable L K (e y).1 ∧ (e x).2 ∈ LieKernel.stable R K (e y).2
  rational : ∀ x z, x ∈ orbit (rationalPoints H) z ↔
    (e x).1 ∈ orbit (rationalPoints L) (e z).1 ∧ (e x).2 ∈ orbit (rationalPoints R) (e z).2
  measures : ∀ x ∈ LieKernel.stable H K y, ∃ (hx : Regular H x)
    (hl : Regular L (e x).1) (hr : Regular R (e x).2), ProductQuotient Q A B e x hx hl hr

/-- Arbitrary representatives in a product stable class give the tensor
product of the two independently presented stable distributions. -/
def StableProductStatement : Prop :=
  ∀ {F K : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] [Field K] [Algebra F K]
    {H L R : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom H.X.hom] [IsAffineHom L.X.hom] [IsAffineHom R.X.hom]
    [LocallyOfFiniteType H.X.hom] [LocallyOfFiniteType L.X.hom] [LocallyOfFiniteType R.X.hom]
    {ψ : UnitaryAdditiveCharacter F} (Q : Kernel H ψ) (A : Kernel L ψ) (B : Kernel R ψ)
    (e : Space H ≃L[F] (Space L × Space R)) (y : Space H)
    (Y : Orbits H (LieKernel.stable H K y)) (U : Orbits L (LieKernel.stable L K (e y).1))
    (V : Orbits R (LieKernel.stable R K (e y).2))
    (D : Distribution (Space L)) (E : Distribution (Space R)),
    letI := t2Space_of_finiteDimensional F (Space L)
    letI := t2Space_of_finiteDimensional F (Space R)
    Q.IsKernel → ClassProduct K Q A B e y →
    (∀ f, D f = ∑ j, A.J (U.point j) f) → (∀ g, E g = ∑ k, B.J (V.point k) g) →
    ∀ φ, Distribution.tensor D E φ = ∑ i, Q.J (Y.point i) (pullback e.toHomeomorph φ)

end Langlands.Endoscopy.Generic
