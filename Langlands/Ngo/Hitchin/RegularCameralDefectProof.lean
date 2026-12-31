import Langlands.Ngo.Hitchin.RegularCameralDefect
import Langlands.Ngo.Hitchin.TameComponentDiscsProof
import Langlands.Ngo.Hitchin.CameralPicardSupportProof
import Langlands.Ngo.Hitchin.LineFrameDegreeProof
import Langlands.Ngo.Hitchin.PicardDiscProductProof
import Langlands.Ngo.Hitchin.ComponentFrameLevelProof
import Langlands.Ngo.Hitchin.FramedRefinement
import Langlands.AlgebraicGeometry.LangWeil.SpaceFamily.FieldPoints
import Langlands.AlgebraicGeometry.NormalizationActionProof
import Langlands.AlgebraicGeometry.StratifiedMonodromyGeometry

/-! # Marking an arbitrary generically regular fibre and computing its defect -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2500000
set_option maxRecDepth 3000
universe u v w
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Langlands.GroupScheme Langlands.GroupScheme.ActionStabilizer
open Langlands.AlgebraicGeometry Langlands.AlgebraicGeometry.Picard
open Langlands.AlgebraicGeometry.StratifiedMonodromy
open scoped Langlands.Ngo.Local

namespace Langlands.Ngo.Hitchin
attribute [local instance] finite_weylGroup

/-- Mark the normalized split cover anywhere over the regular open, with no
prior choice of a rational point of the original curve. -/
theorem exists_regular_splitComponent {B : Scheme.{u}} {X : Over B}
    [SmoothOfRelativeDimension 1 X.hom] [GeometricallyConnected X.hom] [QuasiCompact X.hom]
    {T C P : Over X.left} {H : GroupScheme X.left}
    {W : Type v} [Group W] {D : Type w} [Group D] {φ : D →* MulAut W}
    (π : T ⟶ C) (rs : C.left.Opens) [IsFinite π.left] [Flat π.left] [Surjective π.left]
    [Etale (π.left ∣_ rs)] [IsFinite P.hom] [Etale P.hom] [Surjective P.hom]
    (F : DeckSections P H φ) (σ : SchemeAction H T) (hπ : σ.IsInvariant π)
    {Ω : Type u} [Field Ω] [IsAlgClosed Ω] {t : Spec (.of Ω) ⟶ B}
    (a : Parameter X C (Over.mk t))
    (hU : (regularOpen X rs a : Set (family X (Over.mk t)).left).Nonempty) :
    ∃ y r L, Set.range (y ≫ π.left) ⊆ (rs : Set _) ∧
      Nonempty (SplitComponent X π F σ hπ a y r L) := by
  have : Smooth X.hom := SmoothOfRelativeDimension.smooth 1 X.hom
  let U := regularOpen X rs a
  let Y := splitCameralCover X P π a
  let d : (family X (Over.mk t)).left ⟶ Spec (.of Ω) := projection X (Over.mk t)
  have : SmoothOfRelativeDimension 1 d :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback t X.hom).flip inferInstance
  have : GeometricallyConnected d :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback t X.hom).flip inferInstance
  have : Surjective Y.hom := MarkedSplitCameralProof.split_surjective X a π
  have : Etale (Y.hom ∣_ U) := MarkedSplitCameralProof.split_etale X rs a π
  have : IsReduced Y.left := (reduced_dim d Y.hom U hU).1
  have : AlgebraicGeometry.IsNoetherian Y.left :=
    stacks_isNoetherian_of_locallyOfFiniteType (Y.hom ≫ d)
  obtain ⟨N, hN⟩ := splitCameralNormalization X P π t a
  have : IsFinite N.hom := hN.1
  let V := Y.hom ⁻¹ᵁ U
  have : IsIso (N.hom ∣_ V) := split_normalization_regular rs hN
  obtain ⟨u, hu⟩ := hU
  obtain ⟨w, hw⟩ := Y.hom.surjective u
  have hw' : w ∈ V := show Y.hom w ∈ U from hw.symm ▸ hu
  let V' := N.hom ⁻¹ᵁ V
  let f : V'.toScheme ⟶ Spec (.of Ω) := V'.ι ≫ N.hom ≫ Y.hom ≫ d
  have : Surjective f := ⟨fun _ => ⟨inv (N.hom ∣_ V) ⟨w, hw'⟩, Subsingleton.elim _ _⟩⟩
  obtain ⟨b, hb⟩ := LangWeil.SpaceFamily.exists_lift_of_surjective f (Ω := Ω) (𝟙 _)
  let z := b ≫ V'.ι
  let y := (z ≫ N.hom) ≫ splitCameralFst X P π a ≫ cameralLift X π a
  let r := (z ≫ N.hom) ≫ splitCameralSnd X P π a ≫ pullback.fst P.hom (family X (Over.mk t)).hom
  let τ := splitCameralAction X a π F σ hπ
  let L := normalizedMonodromyPair N.hom hN τ normalizationAction (z (IsLocalRing.closedPoint Ω))
  have hm : IsSplitMark X a π (𝟙 _) y r (z ≫ N.hom) := by
    refine ⟨?_, rfl, rfl⟩
    change ((b ≫ V'.ι) ≫ N.hom) ≫ Y.hom ≫ d = _
    rw [Category.assoc, Category.assoc]
    exact hb
  have he : y ≫ π.left = (z ≫ N.hom) ≫ Y.hom ≫ a.left := by
    change y ≫ π.left =
      (z ≫ N.hom) ≫ (splitCameralFst X P π a ≫ (cameralCover X π a).hom) ≫ a.left
    simp only [y, Category.assoc, (cameral_isPullback X π a).w]
  refine ⟨y, r, L, ?_, ⟨N.left, LocallyOfFiniteType.isLocallyNoetherian N.hom, N.hom, hN,
    z, hm, normalizedAction N.hom hN τ normalizationAction,
    normalizedAction_comm N.hom hN τ normalizationAction, rfl⟩⟩
  rw [he]
  rintro _ ⟨x, rfl⟩
  exact (b x).property

theorem regularCameralDefect : RegularCameralDefectStatement.{u,v,w} := by
  intro k _ X _ _ _ I _ M N _ _ _ _ _ _ R _ β hk Θ _ _ τ α B δ E W
    P _ _ _ s hs Jc σ h D e he hr J₀
  have : Smooth X.hom := SmoothOfRelativeDimension.smooth 1 X.hom
  intro π rs F σ₀ hπ hsm haf S a U Δ Ω _ _ b p t Xz m
  have hreg := FramedFibre.regularOpen_special_nonempty rs a b
  constructor
  · obtain ⟨_, _, _, _⟩ := toralTwistCover k R β hk X.hom τ α B
    have : IsFinite π.left := twistedMap_finite E.cover_equivariant D
    have : Flat π.left := twistedMap_flat E.cover_equivariant D
    have : Surjective π.left := twistedMap_surjective E.cover_equivariant D
    have : Etale (π.left ∣_ rs) := E.twistedCover_etale D
    exact exists_regular_splitComponent π rs F σ₀ hπ p hreg
  intro y r₀ pair A ht
  obtain ⟨Fr⟩ := AdaptedFrames.nonempty_of_curve X t rs p D hreg
  refine ⟨Fr, ?_⟩
  intro ev hev
  have comp := tameComponentDiscs.{u,v,w,u} k X β hk B E W P s hs e he h D Ω t p hr hreg Fr
  obtain ⟨_, G, hafG, hsmG, E', hE⟩ := comp.2 y r₀ pair A ht
  refine ⟨G, hafG, hsmG, E', ?_⟩
  intro I' _ _ b' C C' j
  let := (Spec.preimage t).hom.toAlgebra
  intro Z
  have hd := (hE I' b').2.2.2.2.2.2.2.1
  have prod : HasPicardDiscProduct X t j := picardDiscProduct k X Ω t j
  obtain ⟨T, ξ, hfin, d, c, Q, hT, hpos, hcoords, hlocal, hlie, hsub, _, hdeg, hp⟩ :=
    cameralPicardSupport k X β hk B E W P s F hs (W.deckSections_frame s hs)
      (W.deckSections_coord s hs) D S a σ₀ hπ (fun _ => W.twistedAction_chart E D) Ω b j hd
  have hprod := hp prod
  refine ⟨hd, ?_, ?_, T, ξ, hfin, d, c, Q, hT, hpos, ?_, hlocal, hlie, hsub,
    hdeg lineFrameDegree, hprod⟩
  · obtain ⟨R', _, _, hdim⟩ := hprod
    have hdef : HasGlobalDefect Xz j m := ⟨R', hdim⟩
    exact ⟨⟨_, hdef⟩, (globalDefect_eq_iff _ _).mpr hdef⟩
  · intro Tfix hf hu
    have level := componentFrameLevel k X β hk B E W P s hs h D e he S a Ω b A b' ht hf hu
    exact ⟨level.1, (level.2 ev hev G E' hd prod).2⟩
  · intro u
    obtain ⟨hu, hframe, hsq, hdisc, hcond⟩ := hcoords u
    exact ⟨⟨d u, hu, hframe⟩, hu, hsq, hdisc, hcond⟩

end Langlands.Ngo.Hitchin
