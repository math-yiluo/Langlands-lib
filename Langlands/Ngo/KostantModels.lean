import Langlands.Ngo.OrdinaryCosetMass
import Langlands.GroupScheme.RelativeIdentityComponent

/-! # The full and neutral Kostant models on the disc -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.GroupScheme Langlands.Endoscopy Langlands.Endoscopy.Nonstandard
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Ngo
open ToralTwist Nonstandard Nonstandard.ReductiveLieOrbit
universe u i y
attribute [local instance] PinnedOrbit.affine

namespace KostantOrbit
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {D : BasedDatum.{i,u,y}} {k : Type u} [Field k] [Algebra k ↥𝒪[F]]
  {ρ : EtaleRightTorsor (Spec (.of ↥𝒪[F])) (basedAutomorphisms D.datum D.base)}
  {A : ToralTwist (Spec.algebraMap k ↥𝒪[F]) ρ (basedAutomorphisms D.datum D.base).subtype}
  {W : A.Weyl} {c : Over.mk (Spec.algebraMap ↥𝒪[F] F) ⟶ A.base.bundle}
  {J : CameralTorus W c} {s : ReductiveLieOrbit J.group}
  {P : PinnedOrbit (A := D) A (J := J) s} (K : KostantOrbit P)
  (a : Over.mk (𝟙 (Spec (.of ↥𝒪[F]))) ⟶ A.base.bundle)
  (ha : c.left = Spec.algebraMap ↥𝒪[F] F ≫ a.left)

/-- Pull back the centralizer of the section along the integral parameter.
The generic identification uses the specified cameral torus comparison. -/
def sectionModel (hf : IsAffineHom K.pair.centralizer.X.hom)
    (hs : Smooth K.pair.centralizer.X.hom) : IntegralModel ↥𝒪[F] F J.group.toGrp where
  group := (baseChange a.left).obj K.pair.centralizer
  affine := isAffineHom_isStableUnderBaseChange.of_isPullback
    (IsPullback.of_hasPullback K.pair.centralizer.X.hom a.left) hf
  flat := by change Flat (pullback.snd K.pair.centralizer.X.hom a.left); infer_instance
  finiteType := by change LocallyOfFiniteType (pullback.snd K.pair.centralizer.X.hom a.left); infer_instance
  genericIso := Descent.pullbackComparison a.left (Spec.algebraMap ↥𝒪[F] F) c.left ha.symm
    K.pair.centralizer ≪≫ K.torus

/-- The two models act through integral conjugation over every valued
extension, and the neutral one has geometrically connected fibres. -/
def HasModels : Prop :=
  ∃ (hf : IsAffineHom K.pair.centralizer.X.hom) (hs : Smooth K.pair.centralizer.X.hom),
    let M := K.sectionModel a ha hf hs
    M.IsSmooth ∧
    ∃ (N : IntegralModel ↥𝒪[F] F J.group.toGrp) (φ : N.Hom M (𝟙 _)),
      IsRelativeIdentityComponent M.group φ.hom ∧ N.IsSmooth ∧ GeometricallyConnected N.group.X.hom ∧
      ∀ (L : Type u) [Field L] [ValuativeRel L] [Algebra F L] [ValuativeExtension F L],
        IntegralConjugation s M L ∧ IntegralConjugation s N L

end KostantOrbit

/-- The actual integral parameter supplies a full model and its neutral
component with the conjugation property required in the twisted count. -/
def KostantModelsStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {D : BasedDatum.{i,u,y}} {k : Type u} [Field k] [Algebra k ↥𝒪[F]], GoodCharacteristic k D.base →
  ∀ {ρ : EtaleRightTorsor (Spec (.of ↥𝒪[F])) (basedAutomorphisms D.datum D.base)}
    {A : ToralTwist (Spec.algebraMap k ↥𝒪[F]) ρ (basedAutomorphisms D.datum D.base).subtype}
    {W : A.Weyl} {c : Over.mk (Spec.algebraMap ↥𝒪[F] F) ⟶ A.base.bundle}
    {J : CameralTorus W c} {s : ReductiveLieOrbit J.group}
    {P : PinnedOrbit (A := D) A (J := J) s} (K : KostantOrbit P)
    (a : Over.mk (𝟙 (Spec (.of ↥𝒪[F]))) ⟶ A.base.bundle)
    (ha : c.left = Spec.algebraMap ↥𝒪[F] F ≫ a.left), K.HasModels a ha

end Langlands.Ngo
