import Langlands.Ngo.Hitchin.TameSheetGeneric
import Langlands.Ngo.Hitchin.TameSheetNeutral
import Langlands.Ngo.Hitchin.ComponentNeutralNorm
import Langlands.AlgebraicGeometry.ClosedFibreOpenIntegrality

/-! # Comparison of the sheet tests on a marked component -/

noncomputable section
universe u v w
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry SemidirectProduct
open Langlands.Endoscopy.Nonstandard Langlands.GroupScheme Langlands.LocalField.TameLaurent
open scoped CategoryTheory.MonObj CategoryTheory.Obj HenselianComponents

namespace Langlands.Ngo.Hitchin
open Local

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 180000

attribute [local instance] SplitComponent.noeth NeutralKernel.Support.Disc.smoothModel
  NeutralKernel.Support.Disc.affineModel

/-- Identify the cyclic stabilizer generator in the Weyl group and transport
    the cameral pairing to its character action. -/
private theorem weyl_generator (R : BasedDatum.{w,u,u}) {Θ : Type v} [Group Θ]
    (δ : Θ →* R.datum.Aut) {L : Subgroup (SemidirectProduct R.datum.weylGroup Θ (weylAction δ))}
    (h : L) (S : Subgroup R.datum.weylGroup) (hi : (Subgroup.zpowers h).map L.subtype = S.map inl) :
    ∃ τ : R.datum.weylGroup, Subgroup.zpowers τ = S ∧ τ ^ orderOf h = 1 ∧
      ∀ x n, R.datum.toPerfPair (τ.val.weightMap x) (cameralRepresentation δ h.val n) =
        R.datum.toPerfPair x n := by
  rw [MonoidHom.map_zpowers] at hi
  obtain ⟨τ, _, hτ⟩ := hi.le (Subgroup.mem_zpowers (L.subtype h))
  refine ⟨τ, ?_, ?_, fun x n => ?_⟩
  · apply Subgroup.map_injective (f := inl) (inl_injective (φ := weylAction δ))
    rw [MonoidHom.map_zpowers, hτ, hi]
  · apply inl_injective (φ := weylAction δ)
    rw [map_pow, hτ, ← map_pow, pow_orderOf_eq_one, map_one, map_one]
  · have hp := cameralRepresentation_pair δ h.val x n
    have he : weylLift δ h.val = τ.val := by
      change weylLift δ (L.subtype h) = τ.val
      rw [← hτ, weylLift_apply]
      change τ.val * δ 1 = τ.val
      rw [map_one, mul_one]
    rw [he] at hp
    exact hp

/-- The parameter orders, extension test, central representatives and neutrality
    test all hold on the same lift of the rotating branch. -/
theorem markedTameSheets : MarkedTameSheetsStatement.{u,v,w} := by
  intro param sheet ext centre div rot R Θ _ δ B X _ _ _ T C P rs π _ _ _ _ J H W F α hπ
    hα hF hcentre k _ _ s a t r L _ A ht ev hev hex branch
  refine ⟨ev, hev, hex, ?_⟩
  intro _ _ _ I _ J₁ K V _ _ _ _ E U b Q Z _ D y hy hI hv d
  let Y : Over (Spec (.of k)) := Over.mk (projection X (Over.mk s))
  have : Smooth X.hom := SmoothOfRelativeDimension.smooth 1 X.hom
  have : SmoothOfRelativeDimension 1 Y.hom :=
    inferInstanceAs (SmoothOfRelativeDimension 1 (pullback.fst s X.hom))
  have : GeometricallyConnected Y.hom :=
    inferInstanceAs (GeometricallyConnected (pullback.fst s X.hom))
  have : IsProper Y.hom := inferInstanceAs (IsProper (pullback.fst s X.hom))
  have : Smooth Y.hom := SmoothOfRelativeDimension.smooth 1 Y.hom
  have : GeometricallyIntegral Y.hom :=
    Langlands.AlgebraicGeometry.geometricallyIntegral_of_smooth_geometricallyConnected _
  have : IsIntegral Y.left := GeometricallyIntegral.isIntegral_of_subsingleton Y.hom
  have curve := A.curve ht
  have := curve.finite
  have := curve.flat
  have := curve.presentation
  let Z₀ := Over.mk (A.projection.left ≫ Y.hom)
  have : IsIntegral Z₀.left := curve.integral
  have : IsProper Z₀.hom := curve.proper
  have : SmoothOfRelativeDimension 1 Z₀.hom := curve.smooth
  obtain ⟨u₀, hu⟩ := (param Y Z₀ A.projection D _ d y.val hy rfl J₁ E).1
  obtain ⟨F₀, _, _, _, _, _, c, ζ, σ, h, hζ, hσ, hn, hchar, hstab, _, m, hm, ho, hc,
    hmy, ψ, hψ, hrot⟩ := branch D y hy hI hv d
  have he : Subgroup.zpowers h = A.stabilizerAt y.val := by
    ext g
    exact (hstab g).symm
  rw [← he] at hI
  obtain ⟨τ, hτ, hp, hpair⟩ := weyl_generator R δ h _ hI
  have hw : τ.val.weightMap ^ orderOf h = 1 := by
    change R.datum.weylGroupRootRep τ ^ _ = 1
    rw [← map_pow, hp, map_one]
  have hfix := fun g => (hstab g).mp
  obtain ⟨l, f, β, hl, hf, _, hβf, hβl, hr, ha₁, ha₀⟩ :=
    sheet A.projection d E y.val hy u₀ hu A.deck h hfix c σ m hm hmy ψ hψ hrot
  let r₀ := (Scheme.ΓSpecIso (.of F₀)).hom.hom
  let ρ := (cameralRepresentation δ).comp L.2.subtype
  refine ⟨u₀, hu, F₀, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    c, ζ, σ, h, τ, _, l, f, r₀, β, hζ, hσ, hn, hτ, hn ▸ hp, hpair, hβf, hβl, hr, ha₁, ha₀, ?_, ?_⟩
  · have : Etale (A.projection.left ∣_ regularOpen X rs a) := A.etale rs
    have trans : DeckTransitive A.deck (regularOpen X rs a) :=
      fun Ω _ _ z z' eq hz => (A.torsor hα hF Ω z z' eq hz).exists
    exact ext A.projection d E A.deck trans U b R.datum ρ Q Z y.val hy h τ.val.weightMap
      hchar hw hfix hpair c ζ σ hσ m hm hmy
      (d.range_field _ (A.regular_nonempty δ ht)) l f β hl hf hβf hβl hr
  · let κ := A.fixedMap δ E U b Q hev ≫ Q.fixedInclusion (A.fixedAction δ E U b)
    obtain ⟨sec, hsur, hsec⟩ := centre R H A.toSplit E U b κ d hcentre
      (A.isChartMap_fixedMap δ E U b Q hev H hex) (d.range_field _ (A.regular_nonempty δ ht))
      l f (d.field_to_disc f hf) τ σ
    refine ⟨sec, hsur, hsec, ?_⟩
    have hκ (g : L.2) : κ ≫ (A.fixedAction δ E U b g).asHom = κ := by
      unfold κ
      rw [Category.assoc, Q.fixedInclusion_act]
    exact d.neutral_on_sheet E A.deck U b R.datum ρ l f r₀ div rot β h τ.val.weightMap
      hchar hw hσ hβf hβl hpair hr κ hκ

end Langlands.Ngo.Hitchin
