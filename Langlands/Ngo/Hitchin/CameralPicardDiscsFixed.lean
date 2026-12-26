import Langlands.Ngo.Hitchin.CameralDiscExists
import Langlands.Ngo.Hitchin.RegularFixedIso
import Langlands.Ngo.Hitchin.SmoothAffineGroup
import Langlands.Ngo.Hitchin.ComponentFixedMap
import Langlands.Ngo.Hitchin.TwistedTorusEvaluation

/-! # The global fixed map: isomorphism over the regular open and disc comparisons

Following Ngô, *Le lemme fondamental pour les algèbres de Lie*, §4.8, the homomorphism
`J_a → J♭_a` from the regular centralizer to the fixed torus of the normalized cameral
cover is an isomorphism over the regular open `U`, and on the completed disc at each
point outside `U` it is the local normalized model. For the fixed map of the evaluation
glued over an adapted family of line frames, the module records the isomorphism over the
regular open (`SplitComponent.fixedMapRegularIso`) and assembles the disc comparisons
`CameralPicardDiscs` (`SplitComponent.cameralPicardDiscs_fixedMap`) from the generic point
criterion, conditionally on the Library statements that criterion and the disc data use. -/

noncomputable section
set_option autoImplicit false
universe u v w d
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Langlands.AlgebraicGeometry.Picard Langlands.GroupScheme
open CommRingCat (ofHom)

namespace Langlands.Ngo.Hitchin

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section Fixed

attribute [local instance] finite_weylGroup
attribute [local instance] SplitComponent.noeth

open DeltaCodimension

variable {k : Type u} [Field k] {X : Over (Spec (.of k))} {K : Type u} [Field K]
  {t : Spec (.of K) ⟶ Spec (.of k)}
  {M : Type u} [AddCommGroup M] {I : Type w} [Finite I] {N : Type u} [AddCommGroup N]
  {R : RootDatum I M N} {Θ : Type v} [Group Θ] {ρ : EtaleRightTorsor X.left Θ}
  {act : Θ →* R.Aut} {Tw : ToralTwist X.hom ρ act}
  {dl : ToralDilation k R} (E : Tw.Dilation dl) (D : LineBundle X.left)
  {J : CommGroupScheme Tw.base.bundle.left}
  {σ : Dilation ((Over.map Tw.base.bundle.hom).obj J.X)}
  (h : GroupDilation J.toGrp (.ofGm E.baseAction) σ)
  {a : Parameter X (E.twistedBase D) (Over.mk t)}
  {P : Over X.left} (sP : ρ.F.obj (op P))
  (u : Cameral.Evaluation Tw J.toGrp)
  (Fr : AdaptedFrames (E.twistedRegular D) a D)
  (he : u.Regular) (hd : CameralDilationStatement.{u,v,w,u})
  (ht : TwistedTorusChartStatement.{u,v,w,u})
  (hs : ∀ Z : Over X.left, Function.Bijective fun t : Z ⟶ P => ρ.F.map t.op sP) (W : Tw.Weyl)
  {t₁ : Spec (.of K) ⟶ (E.twistedSpace D).left} {r₁ : Spec (.of K) ⟶ P.left}
  {Lw : Subgroup (SemidirectProduct R.weylGroup Θ (weylAction act)) ×
    Subgroup (SemidirectProduct R.weylGroup Θ (weylAction act))}
  (Sc : SplitComponent X (E.twistedCover D) (W.deckSections sP hs) (W.twistedAction E D)
    (W.twistedAction_invariant E D) a t₁ r₁ Lw)
  {ιb : Type d} [Fintype ιb] [Fintype Lw.2]
  {J₁ K₁ V₁ : CommGroupScheme (family X (Over.mk t)).left}
  (Er : UnitRestriction Sc.projection.left J₁) (U : PowerCoordinates J₁ K₁ ιb)
  (bb : Module.Basis ιb ℤ N) (Q : PowerCoordinates K₁ V₁ Lw.2)

namespace SplitComponent

/-- The fixed map of the glued evaluation followed by the inclusion of the fixed torus is a
chart map for the line twisted regular chart. -/
theorem isChartMap_gluedFixedMap
    (hev : (Fr.evaluation sP E D u h he hd ht hs W).RespectsDeck act (W.deckSections sP hs)
      (W.twistedAction E D) (W.twistedAction_invariant E D)) :
    Er.IsChartMap (R := R) Sc.toSplit U bb (cameralLineChart sP u he E h hd ht hs W D)
      (Sc.fixedMap act Er U bb Q hev ≫ Q.fixedInclusion (Sc.fixedAction act Er U bb)) :=
  Sc.isChartMap_fixedMap act Er U bb Q hev _ (Fr.evaluation_extends sP E D u h he hd ht hs W)

/-- Over the regular open, the base change of the fixed map of the glued evaluation is an
isomorphism from the regular centralizer to the fixed torus. -/
def fixedMapRegularIso [SmoothOfRelativeDimension 1 X.hom] [IsProper X.hom]
    [GeometricallyConnected X.hom] [PerfectField K]
    [IsFinite (E.twistedCover D).left] [IsFinite P.hom]
    [Etale ((E.twistedCover D).left ∣_ E.twistedRegular D)] [Etale P.hom]
    [IsNoetherian (splitCameralCover X P (E.twistedCover D) a).left]
    (hα : SimplyTransitiveOver X (E.twistedRegular D) (E.twistedCover D) (W.twistedAction E D))
    (ht₁ : Set.range (t₁ ≫ (E.twistedCover D).left) ⊆ E.twistedRegular D)
    (hev : (Fr.evaluation sP E D u h he hd ht hs W).RespectsDeck act (W.deckSections sP hs)
      (W.twistedAction E D) (W.twistedAction_invariant E D)) :
    (CommGroupScheme.baseChange (regularOpen X (E.twistedRegular D) a).ι).obj
        (centralizer X (h.commGroup (scalarTwist σ D) (scalarTwist (.ofGm E.baseAction) D)) a) ≅
      (CommGroupScheme.baseChange (regularOpen X (E.twistedRegular D) a).ι).obj
        (Q.fixedGroup (Sc.fixedAction act Er U bb)) :=
  Sc.regularFixedIso act Er U bb Q (cameralLineChart sP u he E h hd ht hs W D) hα
    (W.deckSections_isSplitting sP hs) ht₁ (Sc.fixedMap act Er U bb Q hev)
    (isChartMap_gluedFixedMap E D h sP u Fr he hd ht hs W Sc Er U bb Q hev)

/-- The isomorphism `fixedMapRegularIso` is the base change of the fixed map. -/
theorem fixedMapRegularIso_hom [SmoothOfRelativeDimension 1 X.hom] [IsProper X.hom]
    [GeometricallyConnected X.hom] [PerfectField K]
    [IsFinite (E.twistedCover D).left] [IsFinite P.hom]
    [Etale ((E.twistedCover D).left ∣_ E.twistedRegular D)] [Etale P.hom]
    [IsNoetherian (splitCameralCover X P (E.twistedCover D) a).left]
    (hα : SimplyTransitiveOver X (E.twistedRegular D) (E.twistedCover D) (W.twistedAction E D))
    (ht₁ : Set.range (t₁ ≫ (E.twistedCover D).left) ⊆ E.twistedRegular D)
    (hev : (Fr.evaluation sP E D u h he hd ht hs W).RespectsDeck act (W.deckSections sP hs)
      (W.twistedAction E D) (W.twistedAction_invariant E D)) :
    (fixedMapRegularIso E D h sP u Fr he hd ht hs W Sc Er U bb Q hα ht₁ hev).hom =
      (CommGroupScheme.baseChange (regularOpen X (E.twistedRegular D) a).ι).map
        (Sc.fixedMap act Er U bb Q hev) :=
  rfl

/-- Over the regular open, the base change of the fixed map of the glued evaluation is
invertible. -/
theorem isIso_regular_fixedMap [SmoothOfRelativeDimension 1 X.hom] [IsProper X.hom]
    [GeometricallyConnected X.hom] [PerfectField K]
    [IsFinite (E.twistedCover D).left] [IsFinite P.hom]
    [Etale ((E.twistedCover D).left ∣_ E.twistedRegular D)] [Etale P.hom]
    [IsNoetherian (splitCameralCover X P (E.twistedCover D) a).left]
    (hα : SimplyTransitiveOver X (E.twistedRegular D) (E.twistedCover D) (W.twistedAction E D))
    (ht₁ : Set.range (t₁ ≫ (E.twistedCover D).left) ⊆ E.twistedRegular D)
    (hev : (Fr.evaluation sP E D u h he hd ht hs W).RespectsDeck act (W.deckSections sP hs)
      (W.twistedAction E D) (W.twistedAction_invariant E D)) :
    IsIso ((CommGroupScheme.baseChange (regularOpen X (E.twistedRegular D) a).ι).map
      (Sc.fixedMap act Er U bb Q hev)) :=
  Sc.isIso_regular_of_chartMap act Er U bb Q (cameralLineChart sP u he E h hd ht hs W D) hα
    (W.deckSections_isSplitting sP hs) ht₁ (Sc.fixedMap act Er U bb Q hev)
    (isChartMap_gluedFixedMap E D h sP u Fr he hd ht hs W Sc Er U bb Q hev)

/-- The disc comparisons of the fixed map of the glued evaluation: given the generic point
criterion, the disc normalization statement and the presentation statement, smoothness of
the base group `J` and of `J₁`, and the order of `Lw.2` invertible on the curve, the fixed
map satisfies `CameralPicardDiscs` at every point outside the regular open. -/
theorem cameralPicardDiscs_fixedMap (hG : CameralPicardDiscsOfGenericStatement.{u,w,v,u})
    (hN : DiscNormalizationStatement.{u,v,w}) (hP : ComponentPresentationStatement.{u,v,w})
    [IsAlgClosed K] [SmoothOfRelativeDimension 1 X.hom] [IsProper X.hom]
    [GeometricallyConnected X.hom]
    [Module.Free ℤ M] [Module.Finite ℤ M] [Module.Free ℤ N] [Module.Finite ℤ N] [R.IsReduced]
    {b : R.Base} (hg : GoodCharacteristic k b)
    [IsFinite (E.twistedCover D).left] [Flat (E.twistedCover D).left] [IsFinite P.hom]
    [Etale P.hom] [Etale ((E.twistedCover D).left ∣_ E.twistedRegular D)]
    [IsNoetherian (splitCameralCover X P (E.twistedCover D) a).left]
    [IsAffineHom Sc.projection.left]
    [IsAffineHom (Sc.ν ≫ (splitCameralCover X P (E.twistedCover D) a).hom)]
    (hα : SimplyTransitiveOver X (E.twistedRegular D) (E.twistedCover D) (W.twistedAction E D))
    (ht₁ : Set.range (t₁ ≫ (E.twistedCover D).left) ⊆ E.twistedRegular D)
    (hV : (regularOpen X (E.twistedRegular D) a : Set (family X (Over.mk t)).left).Nonempty)
    (hr : u.IsRoot)
    (hev : (Fr.evaluation sP E D u h he hd ht hs W).RespectsDeck act (W.deckSections sP hs)
      (W.twistedAction E D) (W.twistedAction_invariant E D))
    (hJ : IsSmoothAffineGroup J) (hJ₁ : IsSmoothAffineGroup J₁)
    (hn : IsUnit (Fintype.card Lw.2 : Γ((family X (Over.mk t)).left, ⊤))) :
    CameralPicardDiscs E a (Sc.fixedMap act Er U bb Q hev) := by
  have hJ₀ := isSmoothAffineGroup_centralizer X a
    (GroupDilation.isSmoothAffineGroup_commGroup h (scalarTwist σ D)
      (scalarTwist (.ofGm E.baseAction) D) hJ)
  have hH := PowerCoordinates.isSmoothAffineGroup_fixedGroup U Q
    (Sc.fixedAction act Er U bb) hJ₁ hn
  exact cameralPicardDiscs_of_generic E hG b hg a (Sc.fixedMap act Er U bb Q hev) hV
    hJ₀.1 hH.1 hJ₀.2 hH.2
    (isIso_regular_fixedMap E D h sP u Fr he hd ht hs W Sc Er U bb Q hα ht₁ hev)
    (hasGenericDiscComparisons_fixedMap E D h sP u Fr he hd ht hs W Sc Er U bb Q hN hP hg hα
      ht₁ hV hr hev)

end SplitComponent

end Fixed

end Langlands.Ngo.Hitchin
