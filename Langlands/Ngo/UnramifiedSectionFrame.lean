import Langlands.Ngo.KostantModels
import Langlands.Ngo.OrdinaryInertia
import Langlands.Ngo.UnramifiedComponents

/-! # The geometric generic point of a section of the unramified Kostant model -/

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

open LocalGalois.Separable GroupScheme.GaloisPointComparison Opposite

/-- The map from the unramified integers to the original disc as an over morphism. -/
def unramifiedDisc (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] :
    Over.mk (Spec.map (CommRingCat.ofHom (integerToFixedField F))) ⟶
      Over.mk (𝟙 (Spec (.of ↥𝒪[F]))) :=
  Over.homMk _ (Category.comp_id (Spec.map (CommRingCat.ofHom (integerToFixedField F))))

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
  (hf : IsAffineHom K.pair.centralizer.X.hom) (hs : Smooth K.pair.centralizer.X.hom)

/-- Express the model over the unramified integers by one pullback. -/
def unramifiedSectionIso : (K.sectionModel a ha hf hs).baseChangeUnramified.group ≅
    (baseChange (unramifiedDisc F ≫ a).left).obj K.pair.centralizer :=
  Descent.pullbackComparison a.left (unramifiedDisc F).left _ rfl K.pair.centralizer

end KostantOrbit

/-- Evaluating a section in the generic torus and extending to the separable closure
recovers the pullback of the original section, also in the split group frame. -/
def UnramifiedSectionFrameStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {D : BasedDatum.{i,u,y}} {k : Type u} [Field k] [Algebra k ↥𝒪[F]]
    {ρ : EtaleRightTorsor (Spec (.of ↥𝒪[F])) (basedAutomorphisms D.datum D.base)}
    {A : ToralTwist (Spec.algebraMap k ↥𝒪[F]) ρ (basedAutomorphisms D.datum D.base).subtype}
    {W : A.Weyl} {c : Over.mk (Spec.algebraMap ↥𝒪[F] F) ⟶ A.base.bundle}
    {J : CameralTorus W c} {s : ReductiveLieOrbit J.group}
    {P : PinnedOrbit (A := D) A (J := J) s} (K : KostantOrbit P)
    (a : Over.mk (𝟙 (Spec (.of ↥𝒪[F]))) ⟶ A.base.bundle)
    (ha : c.left = Spec.algebraMap ↥𝒪[F] F ≫ a.left)
    (hf : IsAffineHom K.pair.centralizer.X.hom) (hs : Smooth K.pair.centralizer.X.hom),
    let N := K.sectionModel a ha hf hs
    let b := unramifiedDisc F ≫ a
    let d := unramifiedGenericPoint F
    ∀ (z : rationalPoints ((baseChange b.left).obj K.pair.centralizer)),
      let x := baseChangeBasePointsEquiv b.left K.pair.centralizer z
      let v := baseChangeCoeffEquiv F (inertiaFixedField F) J.group.toGrp
        (unramifiedValue N (K.unramifiedSectionIso a ha hf hs) z)
      let w := GaloisPoint.relativeExtend F (inertiaFixedField F) (SeparableClosure F) J.group.toGrp v
      let T := Over.mk (algebraBaseMap F (SeparableClosure F))
      let y := baseChangePointsEquiv c.left K.pair.centralizer T (w ≫ K.torus.inv.hom.hom)
      y.left = d.left ≫ x.left ∧
        ∀ t : ρ.F.obj (op (Over.mk (unramifiedDisc F).left)),
          ((P.B.splitGroupFrame (ρ.F.map d.op t)).symm
            (K.pair.groupElement (c := parameter c T) y)).left =
          d.left ≫ ((P.B.splitGroupFrame t).symm (K.pair.groupElement (c := b) x)).left

end Langlands.Ngo
