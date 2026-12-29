import Langlands.Ngo.Hitchin.SplitPicardEvaluation
import Langlands.Ngo.Hitchin.ComponentNeutralNorm

/-! # Passing from geometric torus evaluations to both Picard component formulas -/

noncomputable section
universe u v w e
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry SemidirectProduct
open Langlands.Endoscopy.Nonstandard Langlands.GroupScheme Langlands.AlgebraicGeometry
open Langlands.GroupScheme.RelativeIdentityComponent

namespace Langlands.Ngo.Hitchin

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 120000

theorem splitPicardEvaluation : SplitPicardEvaluationStatement.{u,v,w,e} := by
  intro disc rotate param sheet ext centre div rot sheets picard
    R Θ _ _ _ δ B X _ _ _ T C P rs π _ _ _ _ _ _ J J' _ _ _ i hi H H' W F α hπ hα hF hH hc
    hcentre hW evaluation K _ _ k _ _ s a x t r hx ht hr L hL
  obtain ⟨A⟩ := hL.exists_component
  have : IsNoetherian (splitCameralCover X P π a).left := hL.1
  have hreg : Set.range (t ≫ π.left) ⊆ (rs : Set _) := by
    rw [ht]
    rintro _ ⟨u₀, rfl⟩
    change u₀ ∈ regularAt X rs a x
    rw [hx]
    trivial
  have hne := A.regular_nonempty δ hreg
  obtain ⟨ev, hev, hex⟩ := evaluation k s a hne
  refine picard R δ i hi H H' hα hF hH hc a x t r (hW k s) hx ht hr A ?_ K
  refine sheets param sheet ext centre div rot R δ H hα hF hcentre A hreg ev hev hex ?_
  intro D y hy hI hv d
  have htame : (Nat.card (A.stabilizerAt y.val) : k) ≠ 0 := by
    rw [← Subgroup.card_map_of_injective (K := A.stabilizerAt y.val) L.2.subtype_injective,
      hI, Subgroup.card_map_of_injective inl_injective]
    exact (isUnit_of_dvd_unit (Nat.cast_dvd_cast (A.weylInertiaAt y.val).card_subgroup_dvd_card)
      (hW k s)).ne_zero
  let Y : Over (Spec (.of k)) := Over.mk (projection X (Over.mk s))
  have : Smooth X.hom := SmoothOfRelativeDimension.smooth 1 X.hom
  have : SmoothOfRelativeDimension 1 Y.hom :=
    inferInstanceAs (SmoothOfRelativeDimension 1 (pullback.fst s X.hom))
  have : GeometricallyConnected Y.hom :=
    inferInstanceAs (GeometricallyConnected (pullback.fst s X.hom))
  have : IsProper Y.hom := inferInstanceAs (IsProper (pullback.fst s X.hom))
  have curve := A.curve hreg
  have := curve.finite
  have := curve.flat
  let Z := Over.mk (A.projection.left ≫ Y.hom)
  have : SmoothOfRelativeDimension 1 Z.hom := curve.smooth
  have := A.etale rs
  have : Finite (SemidirectProduct R.datum.weylGroup Θ (weylAction δ)) :=
    Finite.of_equiv (R.datum.weylGroup × Θ) SemidirectProduct.equivProd.symm
  exact rotate disc (X := Y) (Z := Z) A.projection d y.val hy rfl A.deck
    (regularOpen X rs a) hne (A.torsor hα hF) (A.stabilizerAt y.val) (fun _ => Iff.rfl) htame

end Langlands.Ngo.Hitchin
