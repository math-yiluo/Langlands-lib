import Langlands.Endoscopy.Weighted.FacetNormalizerCocycle

/-! # A twisted comparison of tame simply connected normalizers -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard Plancherel
open scoped CategoryTheory.MonObj RationalLie

universe i x y r u u'


/-- A homomorphism on a subgroup containing the tame normalizer, equivariant
up to a fixed cocycle on the second cover. Multiplication by the correction
preserves matching of projected normalizers, including for inverse values. -/
def FacetNormalizerComparisonStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
    {N : ℕ}, WaldspurgerGood N (ringChar k) → Module.finrank ℤ D.X ≤ N →
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {L : Type u'} [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    {A' : FieldFrame k L} {B' : TameFrame A'} {Q : TameGrading B'}
    {C : Chart R P} {E : Chart R Q}
    {U : Set D.I} (W : Words U) (t : Transport R k),
    C.NormalizedBy W → E.NormalizedBy W → C.Realizes t → E.Realizes t →
  ∀ {H J : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom J.X.hom]
    {H' J' : GroupScheme (Spec (CommRingCat.of L))} [IsAffineHom J'.X.hom]
    (d : H ⟶ C.G) (π : J ⟶ H) (d' : H' ⟶ E.G) (π' : J' ⟶ H'),
    IsSimplyConnectedDerivedCover d π → IsSimplyConnectedDerivedCover d' π' →
    ∃ (M : Subgroup (GeometricLie.Points (SeparableClosure F) J))
      (φ : M →* GeometricLie.Points (SeparableClosure L) J')
      (b : TwistedConjugacy.Cocycle (Gal(SeparableClosure L/L))
        (GeometricLie.Points (SeparableClosure L) J')),
      (∀ a : GeometricLie.Points (SeparableClosure F) J,
        (∀ ρ ∈ B.tameField.fixingSubgroup, ρ • a = a) →
        (∀ t, ∃ t',
          let z := a ≫ (π ≫ d).hom.hom
          z * C.point t * z⁻¹ = C.point t') → a ∈ M) ∧
      IsLocallyConstant b.val ∧ (∀ σ' ∈ B'.tameField.fixingSubgroup, b.val σ' = 1) ∧
      (∀ (τ : TameOperator k) (σ : Gal(SeparableClosure F/F)) (σ' : Gal(SeparableClosure L/L)),
        τ.RealizedBy B σ → τ.RealizedBy B' σ' → ∀ a a' : M, a'.val = σ • a.val →
          φ a' = b.val σ' * (σ' • φ a) * (b.val σ')⁻¹) ∧
      ∀ (σ' : Gal(SeparableClosure L/L)) (a : M),
        let z := a.val ≫ (π ≫ d).hom.hom
        let z' := (φ a * b.val σ') ≫ (π' ≫ d').hom.hom
        C.PairedNormalizers E z z' ∧ C.PairedNormalizers E z⁻¹ z'⁻¹

end Langlands.Endoscopy.Weighted.Facet
