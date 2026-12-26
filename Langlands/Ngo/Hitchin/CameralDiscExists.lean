import Langlands.Ngo.Hitchin.CameralDiscSquareGlobal
import Langlands.Ngo.Hitchin.SmoothCurveFormalDisc
import Langlands.Ngo.Hitchin.DiscChartArc
import Langlands.Ngo.Hitchin.DiscNormalization
import Langlands.Ngo.Hitchin.ComponentPresentation
import Langlands.Ngo.Hitchin.DiscDominance
import Langlands.Ngo.Hitchin.DiscLaurent
import Langlands.Ngo.DeltaCodimension.FramedCoverPoint
import Langlands.Ngo.DeltaCodimension.DiscFrames
import Langlands.Ngo.Local.LieDefectIndexProof

/-! # Disc comparisons of the global fixed map at every point outside the regular open

Following Ngô, *Le lemme fondamental pour les algèbres de Lie*, §4.8, the homomorphism
`J_a → J♭_a` is compared with the local normalized models on the completed discs at the
points outside the regular open `U`. On a smooth curve, every such point is the centre of a
formal disc inside one of the opens of an adapted family of line frames
(`AdaptedFrames.exists_formalDisc`). On such a disc the module defines the arc of the
parameter in the disc line frame (`AdaptedFrames.discArc`), and, given the disc
normalization statement `SplitComponent.DiscNormalizationStatement` and the presentation
statement `SplitComponent.ComponentPresentationStatement`, proves that the fixed map of the
glued evaluation has the per-point input `HasGenericDiscComparisons` of the generic point
criterion (`SplitComponent.hasGenericDiscComparisons_fixedMap`). -/

noncomputable section
set_option autoImplicit false
universe u v w d
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Langlands.AlgebraicGeometry.Picard Langlands.GroupScheme
open CommRingCat (ofHom)

namespace Langlands.Ngo.Hitchin

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section Point

variable {k K : Type u} [Field k] [Field K] {X : Over (Spec (.of k))}
  {t : Spec (.of K) ⟶ Spec (.of k)}

/-- The closed point of a formal disc centred at `x` is the marked point of `x`. -/
theorem FormalDisc.map_closedPoint (d : FormalDisc X t) (x : Over.mk t ⟶ X)
    (hd : d.point = x.left) :
    d.map (IsLocalRing.closedPoint (PowerSeries K)) = mark X x (IsLocalRing.closedPoint K) := by
  have hm : Spec.map (ofHom (PowerSeries.constantCoeff (R := K))) ≫ d.map = mark X x := by
    refine (IsPullback.of_hasPullback (Over.mk t).hom X.hom :
      IsPullback (projection X (Over.mk t)) (family X (Over.mk t)).hom _ X.hom).hom_ext ?_ ?_
    · rw [Category.assoc, d.over, mark_projection, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
      have hc : (PowerSeries.constantCoeff (R := K)).comp (PowerSeries.C (R := K)) =
          RingHom.id K := RingHom.ext fun c => PowerSeries.constantCoeff_C c
      rw [hc, CommRingCat.ofHom_id, Spec.map_id]
      rfl
    · rw [Category.assoc]
      exact hd.trans (pullback.lift_snd _ _ _).symm
  have : IsLocalHom (ofHom (PowerSeries.constantCoeff (R := K))).hom :=
    IsLocalHom.of_surjective _ fun c => ⟨PowerSeries.C c, PowerSeries.constantCoeff_C c⟩
  rw [← hm, Scheme.Hom.comp_apply]
  exact congrArg d.map (Spec_closedPoint (f := ofHom (PowerSeries.constantCoeff (R := K)))).symm

/-- A formal disc whose closed point lies in an open lies in it. -/
theorem FormalDisc.range_subset (d : FormalDisc X t) (V : (family X (Over.mk t)).left.Opens)
    (hV : d.map (IsLocalRing.closedPoint (PowerSeries K)) ∈ V) : Set.range d.map ⊆ V := by
  rintro _ ⟨z, rfl⟩
  exact ((IsLocalRing.specializes_closedPoint z).map d.map.continuous).mem_open V.isOpen hV

end Point

section Frames

variable {k K : Type u} [Field k] [Field K] {X : Over (Spec (.of k))}
  {t : Spec (.of K) ⟶ Spec (.of k)} {C : Over X.left} {rs : C.left.Opens}
  {a : Parameter X C (Over.mk t)} {D : LineBundle X.left}

/-- On a smooth curve, every point whose closed point lies outside the regular open is the
centre of a formal disc contained in one of the opens of an adapted family of line frames. -/
theorem AdaptedFrames.exists_formalDisc [SmoothOfRelativeDimension 1 X.hom]
    (Fr : AdaptedFrames rs a D) (x : Over.mk t ⟶ X)
    (hx : mark X x (IsLocalRing.closedPoint K) ∉ regularOpen X rs a) :
    ∃ d : FormalDisc X t, d.point = x.left ∧ ∃ i, Set.range d.map ⊆ Fr.W i := by
  obtain ⟨d, hd⟩ := smoothCurveFormalDisc k X K t x.left (Over.w x)
  obtain ⟨i, hi⟩ := Fr.cover _ hx
  refine ⟨d, hd, i, d.range_subset _ ?_⟩
  rw [d.map_closedPoint x hd]
  exact hi

end Frames

section Exists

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

/-- The arc of the parameter on a formal disc `d` inside the open `Fr.W i`: the disc point
of the twisted base read in the disc line frame and a torsor section `s` on the disc, as an
invariant arc over the field of the disc. -/
def AdaptedFrames.discArc (d : FormalDisc X t) (i : Fr.index) (hdi : Set.range d.map ⊆ Fr.W i)
    (s : ρ.F.obj (op (Over.mk d.toCurve))) [Algebra k K]
    (hK : Spec.map (ofHom (algebraMap k K)) = t) :
    toralInvariants K R →ₐ[K] PowerSeries K :=
  Local.extendArc (DiscChart.arc E D a d (AdaptedFrames.discLineFrame E D d Fr i hdi) s hK)

/-- The disc point of the base, read in the disc line frame and the section `s`, is the
spectrum of the disc arc followed by the inclusion of the invariants over `k`. -/
theorem AdaptedFrames.discMap_discArc (d : FormalDisc X t) (i : Fr.index)
    (hdi : Set.range d.map ⊆ Fr.W i) (s : ρ.F.obj (op (Over.mk d.toCurve))) [Algebra k K]
    (hK : Spec.map (ofHom (algebraMap k K)) = t) :
    DiscCover.discMap (AdaptedFrames.discArc E D Fr d i hdi s hK) ≫
        Spec.map (ofHom (invariantScalarMap k K R)) =
      (E.baseCoords (AdaptedFrames.discLineFrame E D d Fr i hdi) s
        (DiscChart.base E D a d)).left ≫ pullback.fst _ _ := by
  rw [DiscCover.discMap, ← Spec.map_comp]
  refine Eq.trans ?_ ((DiscChart.param_arc E D a d (AdaptedFrames.discLineFrame E D d Fr i hdi)
    s hK).symm.trans (DiscChart.param_chart E D a d _ s))
  congr 1
  exact CommRingCat.hom_ext (RingHom.ext fun f => Local.extendArc_apply _ f)

namespace SplitComponent

set_option maxHeartbeats 4000000 in
/-- Given the normalization statement on discs and the presentation statement for the marked
component, the fixed map of the glued evaluation has generic disc comparisons at every point
of the geometric curve outside the regular open. -/
theorem hasGenericDiscComparisons_fixedMap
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
      (W.twistedAction E D) (W.twistedAction_invariant E D)) :
    HasGenericDiscComparisons E a (Sc.fixedMap act Er U bb Q hev) := by
  let := (Spec.preimage t).hom.toAlgebra
  have hK : Spec.map (ofHom (algebraMap k K)) = t := DiscChart.spec_preimage_algebra
  have hgK : GoodCharacteristic K b := by
    unfold GoodCharacteristic at hg ⊢
    rwa [← Algebra.ringChar_eq k K]
  have hF := W.deckSections_isSplitting sP hs
  dsimp only [HasGenericDiscComparisons]
  intro x hx
  obtain ⟨d, hdx, i, hdi⟩ := Fr.exists_formalDisc x hx
  let rD := AdaptedFrames.discLineFrame E D d Fr i hdi
  obtain ⟨s'⟩ := DiscCover.torsorFrame d.toCurve ρ
  obtain ⟨f₀, hsf⟩ := (hs (Over.mk d.toCurve)).surjective s'
  let a₀ := DiscChart.arc E D a d rD s' hK
  have hp : Cameral.FixedChart.param s' (DiscChart.chart E D a d rD) =
      Spec.map (ofHom a₀.toRingHom) := DiscChart.param_arc E D a d rD s' hK
  let α := AdaptedFrames.discArc E D Fr d i hdi s' hK
  have ha : DiscCover.discMap α ≫ Spec.map (ofHom (invariantScalarMap k K R)) =
      (E.baseCoords rD s' (DiscChart.base E D a d)).left ≫ pullback.fst _ _ :=
    AdaptedFrames.discMap_discArc E D Fr d i hdi s' hK
  have hreg : (DiscChart.base E D a d).left ⁻¹ᵁ E.twistedRegular D ≠ ⊥ := by
    have h₀ := d.extend_preimage_ne_bot (RingHom.id K) spec_id_comp
      (regularOpen X (E.twistedRegular D) a) hV
    rw [FormalDisc.extend_id] at h₀
    exact h₀
  have hne := DiscCover.discriminant_ne_zero E d.toCurve rD s' (DiscChart.base E D a d) α ha hreg
  obtain ⟨hfin, -⟩ := Local.lieDefectIndex K I M N R b hgK α hne
  obtain ⟨y, hy, hpb, hw⟩ := DiscCover.framed_square_point E W (W.twistedAction E D)
    (fun Z r w x => W.twistedAction_chart E D r w x) d.toCurve rD s' (DiscChart.base E D a d) α ha
    sP (W.deckSections sP hs) (fun w => W.deckSections_coord sP hs w) f₀ hsf
  have hSd : (d.map ≫ a.left) ≫ (E.twistedBase D).hom = d.toCurve := by
    rw [Category.assoc, Over.w a]
  let p := DiscCover.discProjection α
  let f₀' : Over.mk ((d.map ≫ a.left) ≫ (E.twistedBase D).hom) ⟶ P :=
    Over.homMk f₀.left (by rw [hSd]; exact Over.w f₀)
  let iS : Over.mk (p ≫ ((d.map ≫ a.left) ≫ (E.twistedBase D).hom)) ⟶
      Over.mk ((d.map ≫ a.left) ≫ (E.twistedBase D).hom) := Over.homMk p rfl
  let i₀ : Over.mk (p ≫ d.toCurve) ⟶ Over.mk d.toCurve := Over.homMk p rfl
  let e : Over.mk (p ≫ ((d.map ≫ a.left) ≫ (E.twistedBase D).hom)) ⟶ Over.mk (p ≫ d.toCurve) :=
    Over.homMk (𝟙 _) (by rw [Category.id_comp, hSd])
  let y' : Over.mk (p ≫ ((d.map ≫ a.left) ≫ (E.twistedBase D).hom)) ⟶ E.twistedSpace D :=
    Over.homMk y.left ((Over.w y).trans (congrArg (p ≫ ·) hSd.symm))
  have hy' : y' = e ≫ y := Over.OverMorphism.ext (Category.id_comp y.left).symm
  have h1 : iS ≫ f₀' = e ≫ i₀ ≫ f₀ :=
    Over.OverMorphism.ext (Category.id_comp (p ≫ f₀.left)).symm
  have hw' : ∀ w : R.weylGroup,
      Spec.map (ofHom (Local.cameralAction α w⁻¹).toRingHom) ≫ y'.left =
        ((W.twistedAction E D).act (iS ≫ f₀' ≫ (W.deckSections sP hs).coord w) y').left := by
    intro w
    have h1' : iS ≫ f₀' ≫ (W.deckSections sP hs).coord w =
        e ≫ i₀ ≫ f₀ ≫ (W.deckSections sP hs).coord w := by
      simpa only [Category.assoc] using congrArg (· ≫ (W.deckSections sP hs).coord w) h1
    rw [h1', hy', ← SchemeAction.naturality]
    change Spec.map _ ≫ 𝟙 _ ≫ y.left = 𝟙 _ ≫ ((W.twistedAction E D).act (i₀ ≫ f₀ ≫ _) y).left
    rw [Category.id_comp, Category.id_comp]
    exact hw w
  have := hfin
  obtain ⟨fN, hfN, hfρ, hn, hfst, hsnd⟩ := hN b hgK Sc hF d α hne f₀' y' hpb hw'
  have hc := hP Sc hα hF ht₁ d.map
  refine ⟨α, d, hdx, ?_, rD, s', DiscChart.discMap_extendArc E D a d rD s' a₀ hp⟩
  exact isCameralDiscMapOnGenericPoints_fixedMap E D h d sP f₀ s' hsf u Fr he hd ht hs W Sc Er U
    bb Q hg a₀ fN hfN hfρ hc hn i hdi hp hr y hy hfst hsnd hev

end SplitComponent

end Exists

end Langlands.Ngo.Hitchin
