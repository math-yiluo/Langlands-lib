import Langlands.Endoscopy.Weighted.FacetHeckeOrbit
import Langlands.Endoscopy.Weighted.FacetHeckeTwistedRay
import Langlands.Endoscopy.Weighted.FacetHeckeTranslationProof
import Langlands.Endoscopy.Weighted.FacetIwahoriIndexProof
import Langlands.Endoscopy.Weighted.FacetIwahoriLiftProof

/-! # The geometric comparisons for the normalized Hecke formula -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard
open scoped CategoryTheory.MonObj

universe i x y r u w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 20000

private theorem move_middle {G H : Type*} [Group G] [AddCommGroup H]
    (height : G → H) (l : H) (a d g g' g₁ g₂ i k : G)
    (hd : ∀ x, height (d * x) = l + height x) (he : d * a = g * g₂)
    (hm : ∀ x, height (g * (g₂ * i * g₂⁻¹ * x)) = height (g * (k * x))) (x : G) :
    height (a * (i * ((g₂⁻¹ * g' * g₁) * x))) =
      height (a * ((g₂⁻¹ * g' * g₁) * ((g₁⁻¹ * (g'⁻¹ * k * g') * g₁) * x))) := by
  apply add_left_cancel (a := l)
  rw [← hd, ← hd, ← mul_assoc d, ← mul_assoc d, he]
  simpa [mul_assoc] using hm (g' * (g₁ * x))

/-- The geometric orbit comparisons for the grade-kernel height law. -/
theorem heckeOrbit : HeckeOrbitStatement.{i,x,y,r,u,w} := by
  classical
  intro D I R S T q k _ _ F _ _ _ _ A B P V _ _ _ e W t v₀ v v' c₀ N
    hN hD he h₀ hv _ Y Z U J b τ m hm hb hc n n' n₁ n₂ n₅ l₄ hidx hflat
  have hl (w : t.iwahoriWeyl v₀) : ∃ y, Y.C.Lifts t w y := by
    obtain ⟨y, -, hy⟩ := (iwahoriWeylLift hN hD he h₀ Y).1 w
    exact ⟨y, hy⟩
  have hi := iwahoriIndex hN hD he h₀ hc.1 hc.2.1 Y
  obtain ⟨hr, hn', ⟨n₄, h₄, hprod, h₅⟩, p₁, p₂, hp₁, hs₁, hp₂, hs₂,
    σ, z₂, z', z₁, hσ, hz₂, hz₁, hz', hτ⟩ := hidx
  obtain ⟨g, hg⟩ := hl n
  obtain ⟨g', hg'⟩ := hl n'
  obtain ⟨g₁, hg₁⟩ := hl n₁
  obtain ⟨g₂, hg₂⟩ := hl n₂
  obtain ⟨a, ha⟩ := hl n₅
  let L := Y.C.alcoveFixer t c₀
  let d := g * g₂ * a⁻¹
  have hd : Y.C.Lifts t n₄ d := by
    have hd' := (hg.mul hg₂).mul ha.inverse
    rwa [hprod, mul_inv_cancel_right] at hd'
  have hda : d * a = g * g₂ := inv_mul_cancel_right _ _
  have hdH := heckeTranslationHeight J he h₀ hd h₄
  have hrec₁ (u : U.compact.K) :=
    (U.red_mem_borel_iff hN hD hv hp₁.1 hp₁.2.1 u).mp
  have hrec₂ (u : U.compact.K) :=
    (U.red_mem_borel_iff hN hD hv hp₂.1 hp₂.2.1 u).mp
  have hconj₁ (i) := hg₁.conj_mem_alcoveFixer_iff Y.realizes Y.f hc.1.1 hp₁.1.1 hs₁ i
  have hconj₂ (i) := hg₂.conj_mem_alcoveFixer_iff Y.realizes Y.f hc.1.1 hp₂.1.1 hs₂ i
  have back₁ (z) (hz : z ∈ Y.C.alcoveFixer t p₁) : g₁⁻¹ * z * g₁ ∈ L :=
    (hconj₁ _).mp (by simpa [mul_assoc] using hz)
  have back₂ (z) (hz : z ∈ Y.C.alcoveFixer t p₂) : g₂⁻¹ * z * g₂ ∈ L :=
    (hconj₂ _).mp (by simpa [mul_assoc] using hz)
  have hLK : L ≤ Y.base.model.integralPoints := fun {x} hx =>
    (Y.base.points x).mpr (Y.C.alcoveFixer_le_fixer h₀ hc.1 hc.2.1 hx)
  refine ⟨hLK, a, g₂⁻¹ * g' * g₁, g₁⁻¹, d, ha, (hg₂.inverse.mul hg').mul hg₁, hg₁.inverse,
    ?_, hdH, ?_, ?_, ?_, ?_⟩
  · obtain ⟨i₂, hi₂, i₁, hi₁, heq⟩ := U.factor_of_residual he h₀ hv hm
      (by rw [hflat, hb]) hg hg' hr hn' hrec₁ hrec₂ σ z₂ z' z₁ hσ hz₂ hz₁ hz' hτ
    refine ⟨_, back₂ _ hi₂, _, back₁ _ hi₁, ?_⟩
    rw [← mul_assoc d, hda]
    simpa only [mul_assoc, mul_inv_cancel_left, inv_mul_cancel_left, mul_inv_cancel,
      mul_one, one_mul] using heq
  · intro i hiL
    have hsame : t.SameAlcove ((1 : t.iwahoriWeyl v₀).val c₀) c₀ := hc.1.sameAlcove
    obtain ⟨k, hk, hmove⟩ := J.heightVector_grade_move hN hD hl hi hc h₀ hc.1 hc.2.1 hsame
      (fun _ _ h => h) hiL
    have hfix := ha v₀ h₀
    rw [h₅] at hfix
    let hr₀ := fun r => Y.realizes.leading_range r h₀ Y.f
    have hk' : a⁻¹ * k * a ∈ L := by
      apply Y.coordinate_kernel_le_alcoveFixer hN hD h₀ hc.1 hc.2.1
      simpa only [inv_inv] using hfix.symm.conjugate_gradeKernel Y.f hr₀ hr₀ hk
    exact ⟨_, hk', fun x => by simpa [mul_assoc] using hmove (a * x)⟩
  · intro i hiL
    obtain ⟨k, hk, hmove⟩ := J.twisted_grade_move U hN hD hl hi h₀ hc hv hg hp₂ hs₂
      ((hconj₂ i).mpr hiL)
    have hfix := hg' v hv
    rw [hn'] at hfix
    have hk' : g'⁻¹ * k * g' ∈ U.gradeKernel := by
      rw [U.gradeKernel_eq_coordinates hv] at hk ⊢
      let hrv := fun r => Y.realizes.leading_range r hv Y.f
      simpa only [inv_inv] using hfix.symm.conjugate_gradeKernel Y.f hrv hrv hk
    have hj := back₁ _ (U.gradeKernel_le_alcoveFixer hrec₁ hk')
    exact ⟨_, hj, move_middle J.heightVector _ a d g g' g₁ g₂ i k hdH hda hmove⟩
  · intro k hk
    rw [inv_inv]
    exact back₁ _ (U.gradeKernel_le_alcoveFixer hrec₁ hk)
  · intro i hiL
    obtain ⟨k, hk, z, hz, heq⟩ := U.lower_factor hN hD hl hi h₀ hc.1 hv hp₁ hs₁
      ((hconj₁ i).mpr hiL)
    refine ⟨k, hk, z, hz, ?_⟩
    rw [mul_assoc g₁⁻¹, ← heq]
    simp [mul_assoc]

end Langlands.Endoscopy.Weighted.Facet
