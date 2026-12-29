import Langlands.Ngo.Hitchin.PointedStratumDefect
import Langlands.Ngo.Hitchin.PointedCameralFactorsProof
import Langlands.Ngo.Hitchin.CameralDeltaBaseChangeProof
import Langlands.Ngo.Hitchin.TorusChartBaseChangeProof
import Langlands.Ngo.Hitchin.TwistedWeylTorsorProof
import Langlands.Ngo.Hitchin.CameralNormalizationProof
import Langlands.Ngo.Hitchin.PointedStratificationProof
import Langlands.Ngo.Hitchin.PointedMonodromyProof
import Langlands.Ngo.Hitchin.DeltaFreeDeckProof
import Langlands.Ngo.Hitchin.DeckSplitting
import Langlands.Ngo.Hitchin.PicardDiscProductProof
import Langlands.Ngo.ToralTwistTorsorProof
import Langlands.Ngo.GoodCharacteristicProof
import Langlands.AlgebraicGeometry.LangWeil.SpaceFamily.FieldPoints

/-! # Global kernel dimensions on pointed normalization strata -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory AlgebraicGeometry Opposite
universe u v w e
namespace Langlands.Ngo.Hitchin
open Langlands.GroupScheme Langlands.GroupScheme.ActionStabilizer Langlands.GroupScheme.Lie
open Langlands.AlgebraicGeometry Langlands.Topology
open Langlands.AlgebraicGeometry.Picard Langlands.AlgebraicGeometry.AlgebraicSpace
open CategoryTheory.Limits (pullback)
open scoped Langlands.Ngo.Local
attribute [local instance] finite_weylGroup
set_option maxRecDepth 3000
set_option maxHeartbeats 5400000

private theorem chartComparison
    {B₀ B : Scheme.{u}} (X₀ : Over B₀) (X : Over B)
    [Smooth X₀.hom] [QuasiCompact X₀.hom] [Smooth X.hom]
    {b : B ⟶ B₀} {q : X.left ⟶ X₀.left} (h : IsPullback q X.hom X₀.hom b)
    {A₀ : Over B₀} {T₀ C₀ : Over X₀.left} (π₀ : T₀ ⟶ C₀) [IsFinite π₀.left]
    (rs₀ : C₀.left.Opens) (e₀ : (schemeYoneda B₀).obj A₀ ≅ base X₀ C₀)
    {G₀ : GroupScheme X₀.left} (σ₀ : SchemeAction G₀ T₀) (hπ₀ : σ₀.IsInvariant π₀)
    {W : Type v} [Group W] [Finite W] {D : Type w} [Group D] [Finite D] {φ : D →* MulAut W}
    {P₀ : Over X₀.left} [IsFinite P₀.hom] (F₀ : DeckSections P₀ G₀ φ)
    {L : Type e} [AddCommGroup L] [Module.Free ℤ L] [Module.Finite ℤ L]
    (κ : SemidirectProduct W D φ →* (L ≃ₗ[ℤ] L)) :
    let c : ((Over.pullback q).obj C₀).left ⟶ C₀.left := Limits.pullback.fst C₀.hom q
    let rs := c ⁻¹ᵁ rs₀
    let a₀ := evaluation X₀ e₀
    let a := evaluation X (changeRepresentation h e₀)
    let π := (Over.pullback q).map π₀
    let σ := Lie.pullAction q σ₀
    ∀ (hπ : σ.IsInvariant π),
      ∃ (l : (regularBase X rs a).left ⟶ (regularBase X₀ rs₀ a₀).left),
        IsPullback l (regularInclusion X rs a).left (regularInclusion X₀ rs₀ a₀).left
          (Limits.pullback.fst A₀.hom b) ∧
        let Δ := cameralDelta X rs a σ π hπ ((Over.pullback q).obj P₀) (F₀.pullback q) κ
        let Δ₀ := cameralDelta X₀ rs₀ a₀ σ₀ π₀ hπ₀ P₀ F₀ κ
        (∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (z : Spec (.of Ω) ⟶ (regularBase X rs a).left),
          Δ Ω z = Δ₀ Ω (z ≫ l)) ∧
        ∀ z : (regularBase X rs a).left,
          deltaAtPoint _ Δ z = deltaAtPoint _ Δ₀ (l z) := by
  rw [evaluation_changeRepresentation h e₀]
  intro c rs a₀ a π σ hπ
  let f := (Over.mapPullbackAdj b).counit.app A₀
  obtain ⟨l, ⟨hl, -⟩, -⟩ := (parameterBaseChange _ _ X₀ X b q h C₀ A₀ _ f a₀ rs₀).2.2
  obtain ⟨_, _, hgeom, hpoint⟩ := cameralDeltaBaseChange X₀ X h f π₀ rs₀ a₀ σ₀ hπ₀ F₀ κ l hl
  exact ⟨l, hl, hgeom, hpoint⟩

/-- The same stratum value computes the defect over the original base and
on the marked geometric comparison. -/
theorem pointedStratumDefect : PointedStratumDefectStatement.{u,v,w} := by
  intro k₀ _ X₀ _ _ _ I _ M N _ _ _ _ _ _ R _ β hg Θ _ _ τ α U δ₀ E W P₀ hfP heP hsP s hs
    Jc σc hc D ev he hr
  have : Smooth X₀.hom := SmoothOfRelativeDimension.smooth 1 X₀.hom
  intro C₀ rs₀ π₀ Z₀ σ₀ J₀ hsm haf A₀ hA hq e₀ k _ _ b X _ _ hx q h A C' p rs a π σ P Z a₀ Δ₀
  have : Smooth X.hom := SmoothOfRelativeDimension.smooth 1 X.hom
  obtain ⟨_, _, _, _⟩ := toralTwistCover k₀ R _ hg X₀.hom τ α U
  have hst₀ : SimplyTransitiveOver X₀ rs₀ π₀ σ₀ :=
    twistedWeylTorsor X₀ E D W (toralTwistTorsor k₀ R _ hg X₀.hom τ α U W)
  obtain ⟨_, _, _, _, hst, hπ, -⟩ := torusChartBaseChange.{u,v,w,u} X₀ X q rs₀ π₀ σ₀
    (W.twistedAction_invariant E D) hst₀
  have : IsFinite π₀.left := twistedMap_finite E.cover_equivariant D
  obtain ⟨l, hl, hgeom, hpoint⟩ := chartComparison X₀ X h π₀ rs₀ e₀ σ₀ (W.twistedAction_invariant E D)
    Z₀ (deckCharacterAction α) hπ
  refine ⟨hπ, l, hl, ?_⟩
  have : IsProper X.hom := MorphismProperty.of_isPullback h ‹IsProper X₀.hom›
  have : LocallyOfFiniteType A.hom := inferInstanceAs (LocallyOfFiniteType (pullback.snd A₀.hom b))
  have : QuasiCompact A.hom := inferInstanceAs (QuasiCompact (pullback.snd A₀.hom b))
  have := W.finite
  have := W.etale
  have : IsFinite ((GroupScheme.baseChange q).obj W.group).X.hom :=
    inferInstanceAs (IsFinite (pullback.snd W.group.X.hom q))
  have : Etale ((GroupScheme.baseChange q).obj W.group).X.hom :=
    inferInstanceAs (Etale (pullback.snd W.group.X.hom q))
  have : IsFinite P.hom := inferInstanceAs (IsFinite (pullback.snd P₀.hom q))
  have : Etale P.hom := inferInstanceAs (Etale (pullback.snd P₀.hom q))
  have : Surjective P.hom := inferInstanceAs (Surjective (pullback.snd P₀.hom q))
  have hZ : Z.IsSplitting := (W.deckSections_isSplitting s hs).pullback q
  have hW : IsUnit (Nat.card R.weylGroup : k) := by
    have hu := ((weylOrderUnit k₀ I M N R _ hg).2).map (Spec.preimage b).hom
    rwa [map_natCast] at hu
  obtain ⟨Y, m, V₁, hV, -⟩ := (cameralNormalizationRepresentability k X hx A _ _ π rs _ σ hπ a).2
  refine ⟨Y, m, V₁, hV, ?_⟩
  intro x g
  have hstr := pointedStratification k X hx A _ _ π rs _ σ hπ a (fixedMark X x A) Y m V₁ hV
  refine ⟨hstr.2.2.2.2.1, LangWeil.SpaceFamily.exists_lift_of_surjective P.hom (Ω := k) x.left, ?_⟩
  intro S
  let f := forgetToRegular X rs a π (fixedMark X x A)
  let Δ := cameralDelta X rs a σ π hπ P Z (deckCharacterAction α)
  have hδ := deltaConstantOnStrataFreeDeck k X hx A _ _ π rs _ σ hπ a (fixedMark X x A)
    _ _ (weylAction α) P Z M (deckCharacterAction α) hW.ne_zero hZ.deck_free
  choose δ hd using hδ.2 Y m V₁ hV S
  refine ⟨δ, ?_, ?_⟩
  · intro z
    exact (hd _ z rfl).symm.trans (hpoint (f z))
  intro r hr'
  refine ⟨pointedMonodromy k X hx A _ _ π rs _ σ hπ hst _ _ (weylAction α) P Z hZ hW a x r hr'
    Y m V₁ hV S, ?_⟩
  intro L hL Ω _ _ z b₀ n
  have hval : n = Δ₀ Ω b₀ := by
    calc
      n = deltaAtPoint _ Δ ((z ≫ f) (IsLocalRing.closedPoint Ω)) :=
        (hd _ (z (IsLocalRing.closedPoint Ω)) rfl).symm
      _ = Δ Ω (z ≫ f) := deltaAtPoint_closedPoint Δ hδ.1 Ω (z ≫ f)
      _ = Δ₀ Ω ((z ≫ f) ≫ l) := hgeom Ω (z ≫ f)
      _ = Δ₀ Ω b₀ := congrArg (Δ₀ Ω) (Category.assoc z f l)
  refine ⟨hval, ?_⟩
  have hlocal := @pointedCameralFactors.{u,v,w} k₀ _ X₀ _ _ _ I _ M N _ _ _ _ _ _ R _
    β hg Θ _ _ τ α U _ E W P₀ hfP heP hsP s hs Jc σc hc D ev he hr
    hsm haf A₀ e₀ _ X _ b q h l hl.w x hπ r S.strata L hL Ω _ _ z
  intro pz t Xz y r₀ pair
  let i := (Over.mapPullbackAdj b).counit.app A₀
  have hcomp : ComparesParameters a₀ a p i.left (changedFamilyMap h i) := by
    dsimp only [a]
    rw [evaluation_changeRepresentation]
    exact changedParameter_compares h i a₀
  let z₀ : Over.mk t ⟶ regularBase X₀ rs₀ a₀ := Over.homMk b₀ rfl
  have ht : Set.range (y ≫ π₀.left) ⊆ (rs₀ : Set _) :=
    (pointedComponentBaseChange π₀ rs₀ a₀ a hcomp σ₀ (W.twistedAction_invariant E D)
      Z₀ l hl.w x hL z z₀ rfl).2
  obtain ⟨A₁, Fr, hcomp'⟩ := hlocal
  refine ⟨ht, A₁, Fr, ?_⟩
  intro ev₁ hev₁
  obtain ⟨G₁, hafG, hsmG, E', hE⟩ := hcomp'
  refine ⟨G₁, hafG, hsmG, E', ?_⟩
  intro I' _ _ b' C₁ Q j₁
  obtain ⟨hd, H, ξ, hfin, d, c, Q', hS, hpos, hdisc, hQ, hsum, hpi, hlie, hsub, hdeg, hp⟩ :=
    hE b'
  have prod : HasPicardDiscProduct X₀ t j₁ :=
    picardDiscProduct k₀ X₀ Ω t j₁
  have hk := hp prod
  rw [hval]
  refine ⟨hd, ?_, H, ξ, hfin, d, c, Q', hS, hpos, hdisc, hQ, hsum, hpi, hlie, hsub, hdeg, hk⟩
  obtain ⟨R', _, _, hdim⟩ := hk
  have hdef : HasGlobalDefect Xz j₁ (Δ₀ Ω b₀) := ⟨R', hdim⟩
  exact ⟨⟨_, hdef⟩, (globalDefect_eq_iff _ _).mpr hdef⟩

end Langlands.Ngo.Hitchin
