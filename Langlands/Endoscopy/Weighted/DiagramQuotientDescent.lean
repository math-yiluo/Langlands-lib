import Langlands.Endoscopy.Weighted.DiagramConjugateTorus
import Langlands.GroupScheme.GaloisPointRational

/-! # Descent of the torus quotient in an unramified diagram -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted

open GroupScheme GaloisPointComparison LocalGalois.Separable

universe u

/-- Action of a morphism over `K` on coefficient points of the two groups. -/
def diagramExtensionPoints {F K : Type u} [Field F] [Field K] [Algebra F K]
    {G H : GroupScheme (Spec (CommRingCat.of F))} (f : baseChanged F K G ⟶ baseChanged F K H) :
    G.affinePoints (CommAlgCat.of F K) →* H.affinePoints (CommAlgCat.of F K) :=
  (baseChangeCoeffEquiv F K H).toMonoidHom.comp
    ((rationalPoints.map f).comp (baseChangeCoeffEquiv F K G).symm.toMonoidHom)

/-- The map on geometric points identifies the target with the quotient
by the image of `1 - α`. -/
def IsDiagramQuotient {F : Type u} [Field F] (K : Type u) [Field K] [Algebra F K]
    {T U : CommGroupScheme (Spec (CommRingCat.of F))} (α : Aut T.toGrp)
    (q : affinePoints T.toGrp (CommAlgCat.of F K) →* affinePoints U.toGrp (CommAlgCat.of F K)) :
    Prop :=
  Function.Surjective q ∧ ∀ x, q x = 1 ↔ ∃ y, x = y *
    (affinePointsTarget T.toGrp α.asIso.hom (CommAlgCat.of F K) y)⁻¹

/-- The Frobenius correction on the reference tori descends the conjugated
quotient, with its kernel, to the two rational diagram tori. -/
def DiagramQuotientDescentStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    {G H : GroupScheme (Spec (CommRingCat.of F))}
    {S T B U : CommGroupScheme (Spec (CommRingCat.of F))}
    (s : S.toGrp ⟶ G) (t : T.toGrp ⟶ G) (b : B.toGrp ⟶ H) (u : U.toGrp ⟶ H),
    IsMaximalTorus s → IsMaximalTorus t → IsMaximalTorus b → IsMaximalTorus u →
    let K := SeparableClosure F
    let A := CommAlgCat.of F K
    let D := CommGroupScheme.baseChange (algebraBaseMap F K)
    let σ := diagramFrobenius F
    let i := affinePointsTarget T.toGrp t A
    let j := affinePointsTarget U.toGrp u A
    ∀ (g : G.affinePoints A) (h : H.affinePoints A)
      (c : D.obj S ≅ D.obj T) (d : D.obj B ≅ D.obj U),
    GeometricLie.ConjugatesTori K s t g c → GeometricLie.ConjugatesTori K b u h d →
    ∀ (θ : Aut G) (α : Aut T.toGrp) (β : Aut S.toGrp),
    G.affinePointsTarget θ.asIso.hom A g = g → t ≫ θ.asIso.hom = α.asIso.hom ≫ t →
    s ≫ θ.asIso.hom = β.asIso.hom ≫ s →
    ∀ ξ : baseChanged F K T.toGrp ⟶ baseChanged F K U.toGrp,
    let q := diagramExtensionPoints ξ
    IsDiagramQuotient K α q →
    (∀ τ : separableInertia F, τ.val • g = g ∧ τ.val • h = h ∧
      ∀ x, τ.val • q x = q (τ.val • x)) →
    (∀ x y, i y = MulAut.conj (g * (σ • g)⁻¹) (i (σ • x)) →
      σ • j (q x) = MulAut.conj ((σ • h) * h⁻¹) (j (q y))) →
    ∃ π : S.toGrp ⟶ B.toGrp,
      (GroupScheme.baseChange (algebraBaseMap F K)).map π =
        CommGroupScheme.groupHom c.hom ≫ ξ ≫ CommGroupScheme.groupHom d.inv ∧
      IsDiagramQuotient K β (affinePointsTarget S.toGrp π A)

end Langlands.Endoscopy.Weighted
