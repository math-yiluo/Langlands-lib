import Langlands.Automorphic.GroupSchemePlotSmoothRightCovariance
import Langlands.Covering.CentralCoverEnvelopingAction

/-! # Right translates of smooth functions on a finite central covering -/

noncomputable section

universe u v

open AlgebraicGeometry CategoryTheory Filter NumberField
open scoped Classical CategoryTheory.MonObj Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover

open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.InfiniteAdelicGroupPoints Langlands.Automorphic.GroupSchemeFunctions

section Translation

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {π : E →* AdelicGroupPoints F G} {φ : E → ℂ}
  {d : ℕ} {hsmooth : SmoothOfRelativeDimension d G.X.hom}
  (hcalc : AdelicDifferentialCommutator F G hsmooth)

local notation "R∞" => Langlands.GroupScheme.plotSmoothRightAction G (CommAlgCat.of F (InfiniteAdeleRing F))
  (RingEquiv.toRingHom (InfiniteAdeleRing.ringEquiv_mixedSpace F))

private theorem rightTranslate_slice (hπ : IsFiniteCentralCovering π) (hφ : IsSmoothFunction π φ)
    {e b : E} {h : InfinitePlotSmoothFunctions F G} (hh : IsArchimedeanSlice π φ (e * b) h.val) :
    let a := infinite F G (π b)
    IsArchimedeanSlice π (fun x => φ (x * b)) e
      (plotSmoothLeftTranslation F G a⁻¹ (R∞ a h)).val := by
  intro a
  obtain ⟨L, hL, hFixed⟩ := hφ.2.2
  have ht : Tendsto (fun y : E => b⁻¹ * y * b) (𝓝 1) (𝓝 1) :=
    ((continuous_const.mul continuous_id).mul continuous_const).tendsto' 1 1 (by simp)
  apply IsArchimedeanSlice.of_eventually_apply_infinite
  filter_upwards [ht (hh.eventually_apply_infinite hπ hL hFixed)] with y hy
  change φ ((e * y) * b) = (plotSmoothLeftTranslation F G a⁻¹ (R∞ a h)).val (infinite F G (π y))
  change φ ((e * b) * (b⁻¹ * y * b)) = h.val (infinite F G (π (b⁻¹ * y * b))) at hy
  rw [show (e * y) * b = (e * b) * (b⁻¹ * y * b) by group, hy]
  simp only [a, map_mul, map_inv, plotSmoothLeftTranslation_apply, plotSmoothRightAction_apply]

/-- Right translation of a covering function preserves smoothness, with the
finite level conjugated by the translating element. -/
theorem IsSmoothFunction.rightTranslate (hφ : IsSmoothFunction π φ)
    (hπ : IsFiniteCentralCovering π) (b : E) :
    IsSmoothFunction π (fun x => φ (x * b)) := by
  obtain ⟨L, hL, hFixed⟩ := hφ.2.2
  let c : E →* E := (MulAut.conj b⁻¹).toMonoidHom
  have hc (y : E) : c y = b⁻¹ * y * b := by simp [c]
  have hct : Tendsto c (𝓝 1) (𝓝 1) := by
    simp only [show (c : E → E) = fun y => b⁻¹ * y * b from funext hc]
    exact ((continuous_const.mul continuous_id).mul continuous_const).tendsto' 1 1 (by simp)
  refine ⟨hφ.1.comp (continuous_id.mul continuous_const), fun e => ?_,
    ⟨L.comap c, ⟨fun y hy => ?_, ?_⟩, fun y hy e => ?_⟩⟩
  · obtain ⟨h, hh⟩ := hφ.2.1 (e * b)
    exact ⟨_, rightTranslate_slice hπ hφ hh⟩
  · let a := infinite F G (π b)
    have h := hL.1 (c y) hy
    have h' : a⁻¹ * infinite F G (π y) * a = 1 := by
      simpa only [a, hc, map_mul, map_inv] using h
    calc
      infinite F G (π y) = a * (a⁻¹ * infinite F G (π y) * a) * a⁻¹ := by group
      _ = 1 := by rw [h', mul_one, mul_inv_cancel]
  · obtain ⟨U, hU, hUL⟩ := hL.2
    refine ⟨c ⁻¹' U, hct hU, fun y hy hyInf => hUL _ hy ?_⟩
    simp only [hc, map_mul, map_inv, hyInf, mul_one, inv_mul_cancel]
  · change φ ((e * y) * b) = φ (e * b)
    rw [show (e * y) * b = (e * b) * c y by rw [hc]; group]
    exact hFixed (c y) hy _

/-- Under right translation the archimedean enveloping action conjugates
the operator by the infinite adelic projection of the translating element. -/
theorem coverEnvelopingValue_rightTranslate (hπ : IsFiniteCentralCovering π)
    (hφ : IsSmoothFunction π φ) (D : AdelicEnvelopingAlgebra F G hsmooth) (b e : E) :
    coverEnvelopingValue hcalc (hφ.rightTranslate hπ b)
        (adelicEnvelopingConjugation F G hsmooth (infinite F G (π b)) D) e =
      coverEnvelopingValue hcalc hφ D (e * b) := by
  obtain ⟨h, hh⟩ := hφ.2.1 (e * b)
  let a := infinite F G (π b)
  rw [coverEnvelopingValue_of_slice hcalc hπ (hφ.rightTranslate hπ b) _
      (rightTranslate_slice hπ hφ hh), coverEnvelopingValue_of_slice hcalc hπ hφ D hh]
  change (plotSmoothEnvelopingAction F G hsmooth hcalc
      (adelicEnvelopingConjugation F G hsmooth a D)
      (plotSmoothLeftTranslation F G a⁻¹ (R∞ a h))).val 1 = _
  rw [plotSmoothEnvelopingAction_leftTranslation hcalc,
    ← adelicPlotSmoothEnvelopingRightCovariance F G hsmooth hcalc a D h]
  simp only [plotSmoothLeftTranslation_apply, plotSmoothRightAction_apply, mul_one, inv_mul_cancel]

/-- For a connected reductive group, a central enveloping derivative commutes
with right translation on the covering. -/
theorem coverEnvelopingValue_rightTranslate_center (hG : IsConnectedReductive G)
    (hπ : IsFiniteCentralCovering π) (hφ : IsSmoothFunction π φ)
    (z : AdelicEnvelopingCenter F G hsmooth) (b e : E) :
    coverEnvelopingValue hcalc (hφ.rightTranslate hπ b) z.val e =
      coverEnvelopingValue hcalc hφ z.val (e * b) := by
  simpa only [adelicEnvelopingCenterConjugation F G hsmooth hG (infinite F G (π b)) z.val z.property]
    using coverEnvelopingValue_rightTranslate hcalc hπ hφ z.val b e

/-- Every annihilating central ideal of a smooth covering function annihilates
all of its right translates. -/
theorem IsCenterFinite.rightTranslate (hG : IsConnectedReductive G)
    (hπ : IsFiniteCentralCovering π) (hφ : IsSmoothFunction π φ)
    (hZ : IsCenterFinite hsmooth hcalc π φ) (b : E) :
    IsCenterFinite hsmooth hcalc π (fun x => φ (x * b)) := by
  obtain ⟨J, hJ, hAnn⟩ := hZ
  refine ⟨J, hJ, fun z hz e h hh => ?_⟩
  obtain ⟨h', hh'⟩ := hφ.2.1 (e * b)
  change (plotSmoothEnvelopingAction F G hsmooth hcalc z.val h).val 1 = 0
  rw [← coverEnvelopingValue_of_slice hcalc hπ (hφ.rightTranslate hπ b) z.val hh,
    coverEnvelopingValue_rightTranslate_center hcalc hG hπ hφ z b e,
    coverEnvelopingValue_of_slice hcalc hπ hφ z.val hh']
  exact hAnn z hz (e * b) h' hh'

end Translation

/-- Right translation is smooth on covering functions and conjugates
archimedean differentiation. The same central annihilating ideal works for
all translates over a connected reductive group. -/
def CoverSmoothRightTranslationStatement : Prop :=
  ∀ (F : Type u) [Field F] [NumberField F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffine G.X.left]
    (E : Type v) [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    (π : E →* AdelicGroupPoints F G) (d : ℕ) (hsmooth : SmoothOfRelativeDimension d G.X.hom)
    (hcalc : AdelicDifferentialCommutator F G hsmooth),
    IsFiniteCentralCovering π → ∀ (φ : E → ℂ) (hφ : IsSmoothFunction π φ) (b : E),
      ∃ hb : IsSmoothFunction π (fun x => φ (x * b)),
        (∀ (D : AdelicEnvelopingAlgebra F G hsmooth) (e : E),
          coverEnvelopingValue hcalc hb
            (adelicEnvelopingConjugation F G hsmooth (infinite F G (π b)) D) e =
            coverEnvelopingValue hcalc hφ D (e * b)) ∧
        (IsConnectedReductive G → IsCenterFinite hsmooth hcalc π φ →
          IsCenterFinite hsmooth hcalc π (fun x => φ (x * b)))

theorem coverSmoothRightTranslation : CoverSmoothRightTranslationStatement.{u, v} := by
  intro F _ _ G _ E _ _ _ π d hsmooth hcalc hπ φ hφ b
  exact ⟨hφ.rightTranslate hπ b,
    fun D e => coverEnvelopingValue_rightTranslate hcalc hπ hφ D b e,
    fun hG hZ => hZ.rightTranslate hcalc hG hπ hφ b⟩

end Langlands.Covering.CentralCover
