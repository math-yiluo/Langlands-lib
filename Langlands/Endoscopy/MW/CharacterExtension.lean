import Langlands.Endoscopy.MW.WeilPullback
import Langlands.AlgebraicGeometry.PointTopology.RationalPoints
import Langlands.GroupScheme.ZExtension

/-! # Extending a natural character law from tori to reductive groups -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.MW
open Langlands.AlgebraicGeometry.PointTopology

variable {F : Type} [Field F] [TopologicalSpace F]
  {W : Type} [Group W] [TopologicalSpace W]
  (ρ : W →ₜ* (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F))
  {G : GroupScheme (Spec (CommRingCat.of F))}

/-- Continuity for the rational point topology of an affine algebraic group. -/
def PointContinuous (hG : IsConnectedReductive G) (χ : rationalPoints G →* ℂˣ) : Prop :=
  letI := hG.isAffineHom
  letI := isAffine_of_isAffineHom G.X.hom
  letI := rationalPointTopology F G.X
  Continuous χ

/-- Parameter-to-character homomorphisms indexed by connected reductive groups. -/
abbrev CharacterFamily := ∀ (G : GroupScheme (Spec (CommRingCat.of F)))
  (hG : IsConnectedReductive G), CentralParameters ρ hG →* (rationalPoints G →* ℂˣ)

variable [CharZero F]

/-- Functorial torus character assignments on representatives, constant on classes. -/
structure TorusLaw where
  assign : ∀ (T : CommGroupScheme (Spec (CommRingCat.of F))) (hT : IsTorus T.toGrp),
    CentralParameters ρ hT.isConnectedReductive_of_fieldSplitting →* (rationalPoints T.toGrp →* ℂˣ)
  continuous : ∀ (T : CommGroupScheme (Spec (CommRingCat.of F))) (hT : IsTorus T.toGrp) a,
    PointContinuous hT.isConnectedReductive_of_fieldSplitting (assign T hT a)
  congr : ∀ T hT a b, SameParameter ρ a b → assign T hT a = assign T hT b
  natural : ∀ (T U : CommGroupScheme (Spec (CommRingCat.of F))) hT hU (f : T.toGrp ⟶ U.toGrp) a x,
    assign T hT (pullParameter ρ hT.isConnectedReductive_of_fieldSplitting
      hU.isConnectedReductive_of_fieldSplitting f a) x = assign U hU a (rationalPoints.map f x)

/-- The family extends the torus law, descends to classes, has continuous values
and commutes with pullback along every homomorphism of connected reductive groups. -/
def ExtendsLaw (L : TorusLaw ρ) (R : CharacterFamily ρ) : Prop :=
  (∀ (T : CommGroupScheme (Spec (CommRingCat.of F))) (hT : IsTorus T.toGrp),
    R T.toGrp hT.isConnectedReductive_of_fieldSplitting = L.assign T hT) ∧
  (∀ G hG a, PointContinuous hG (R G hG a)) ∧
  (∀ G hG a b, SameParameter ρ a b → R G hG a = R G hG b) ∧
  ∀ G H hG hH (f : G ⟶ H) a x, R G hG (pullParameter ρ hG hH f a) x =
    R H hH a (rationalPoints.map f x)

/-- Every natural torus law extends uniquely. The value can be computed after
lifting the point to any z-extension and passing to any torus presentation
of the lifted parameter. -/
def CharacterExtensionStatement : Prop :=
  ∀ {F : Type} [Field F] [CharZero F] [TopologicalSpace F] [IsTopologicalRing F]
    [T2Space F] [LocallyCompactSpace F] [SecondCountableTopology F]
    {W : Type} [Group W] [TopologicalSpace W]
    (ρ : W →ₜ* (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)) (L : TorusLaw ρ),
    (∃! R : CharacterFamily ρ, ExtendsLaw ρ L R) ∧
    ∀ R, ExtendsLaw ρ L R → ∀ G hG a (z : ZExtension G),
      let hH := z.isZExtension.source_reductive
      (∃ (T : CommGroupScheme (Spec (CommRingCat.of F))) (hT : IsTorus T.toGrp)
        (q : z.H ⟶ T.toGrp), ∃ b, pullParameter ρ hH hT.isConnectedReductive_of_fieldSplitting q b =
          pullParameter ρ hH hG z.p a) ∧
      (∀ x, ∃ y, rationalPoints.map z.p y = x) ∧
      ∀ (T : CommGroupScheme (Spec (CommRingCat.of F))) (hT : IsTorus T.toGrp)
        (q : z.H ⟶ T.toGrp) b, pullParameter ρ hH hT.isConnectedReductive_of_fieldSplitting q b =
          pullParameter ρ hH hG z.p a →
        ∀ y, R G hG a (rationalPoints.map z.p y) = L.assign T hT b (rationalPoints.map q y)

end Langlands.Endoscopy.MW
