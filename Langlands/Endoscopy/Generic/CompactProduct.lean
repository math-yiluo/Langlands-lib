import Langlands.Endoscopy.Generic.ClassCoordinates
import Langlands.BaseChange.CompactCentralizerNormalization

/-! # Product classes with compact-normalized regular centralizers -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open BaseChange HarmonicAnalysis LieKernel MeasureTheory
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie LieKernel.Instances

universe u

/-- Product Haar normalization for groups with largest compact opens and
its application to rational and geometric Lie orbits in a product. -/
def CompactProductStatement : Prop :=
  (∀ {L R H : Type u} [Group L] [Group R] [Group H]
    [TopologicalSpace L] [TopologicalSpace R] [TopologicalSpace H]
    [IsTopologicalGroup L] [IsTopologicalGroup R] [IsTopologicalGroup H]
    [MeasurableSpace L] [MeasurableSpace R] [MeasurableSpace H]
    [BorelSpace L] [BorelSpace R] [BorelSpace H]
    [LocallyCompactSpace L] [LocallyCompactSpace R] [LocallyCompactSpace H]
    [SecondCountableTopology L] [SecondCountableTopology R] [SecondCountableTopology H]
    (l : HasLargestCompactOpenSubgroup L) (r : HasLargestCompactOpenSubgroup R)
    (h : HasLargestCompactOpenSubgroup H) (e : (L × R) ≃ₜ* H),
    (l.haar.prod r.haar).map e = h.haar) ∧
  ∀ {F K : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [Field K] [Algebra F K] {H L R : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom H.X.hom] [IsAffineHom L.X.hom] [IsAffineHom R.X.hom]
    [LocallyOfFiniteType H.X.hom] [LocallyOfFiniteType L.X.hom] [LocallyOfFiniteType R.X.hom]
    {ψ : UnitaryAdditiveCharacter F} (Q : Kernel H ψ) (A : Kernel L ψ) (B : Kernel R ψ)
    (e : Space H ≃L[F] (Space L × Space R))
    (φ : (rationalPoints L × rationalPoints R) ≃ₜ* rationalPoints H)
    (φK : (GeometricLie.Points K L × GeometricLie.Points K R) ≃* GeometricLie.Points K H)
    (E : Additive (lieKernel H K) ≃ₗ[K] (Additive (lieKernel L K) × Additive (lieKernel R K))),
    (∀ x z, e ⁅x, z⁆ = (⁅(e x).1, (e z).1⁆, ⁅(e x).2, (e z).2⁆)) →
    (∀ g x, e (φ g • x) = (g.1 • (e x).1, g.2 • (e x).2)) →
    (∀ x, E (GeometricLie.extend K H x).val =
      ((GeometricLie.extend K L (e x).1).val, (GeometricLie.extend K R (e x).2).val)) →
    (∀ g v, E (adjoint H K (φK g) v) =
      (adjoint L K g.1 (E v).1, adjoint R K g.2 (E v).2)) →
    (A.dg.val.prod B.dg.val).map φ = Q.dg.val →
    (∀ x (hx : Regular H x), ∃ k : HasLargestCompactOpenSubgroup (torus H x),
      (Q.measures x hx).dh = k.haar) →
    (∀ x (hx : Regular L x), ∃ k : HasLargestCompactOpenSubgroup (torus L x),
      (A.measures x hx).dh = k.haar) →
    (∀ x (hx : Regular R x), ∃ k : HasLargestCompactOpenSubgroup (torus R x),
      (B.measures x hx).dh = k.haar) →
    ∀ y, (∀ x ∈ LieKernel.stable H K y,
      Regular H x ∧ Regular L (e x).1 ∧ Regular R (e x).2) → ClassProduct K Q A B e y

end Langlands.Endoscopy.Generic
