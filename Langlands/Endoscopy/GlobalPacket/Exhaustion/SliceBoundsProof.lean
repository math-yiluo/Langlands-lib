import Langlands.Endoscopy.GlobalPacket.Exhaustion.SliceBounds
import Langlands.Global.AdelicL2CommonLevel

/-! # Recovering a local factor by freezing all other coordinates -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Stabilization.Global
open Langlands.Stabilization.Global.HeckeData Langlands.TraceFormula

namespace Langlands.Endoscopy.GlobalPacket.Exhaustion

variable {F : Type} [Field F] [NumberField F] {X : HeckeStage F}
    [LocallyOfFiniteType X.G.X.hom] {σ : Symmetries F X.G}
    {S₀ : Finset (FinitePlace F)} {N : AdelicHaarFactors F X.G (sliceUnits X) (slicePlaces S₀)}
local notation "A" => AdelicGroupPoints F X.G
local notation "Gv" => PlaceGroupPoints F X.G

private theorem freeze {T : Finset (Place F)} {f : X.D.symmetric σ}
    {u : ∀ i, Gv i → ℂ} (hn : f ≠ 0) (h : SeparatedTest N T f.val u) (i : Place F)
    (hi : i ∈ T) : ∃ (y : A) (c : ℂ), ∀ x, u i x = c * f.val (ofPlace F X.G i x * y) := by
  obtain ⟨g, hg⟩ : ∃ g, f.val g ≠ 0 := by
    by_contra! hz
    exact hn (Subtype.ext (funext hz))
  let a : ℂ := (N.scalar : ℝ)
  have ha : a ≠ 0 := by
    unfold a
    exact_mod_cast (show 0 < (N.scalar : ℝ) from N.scalar_pos).ne'
  have he (z : A) : a * f.val z = if ∀ j ∉ T, atPlace F X.G j z ∈ sliceUnits X j then
      ∏ j ∈ T, u j (atPlace F X.G j z) else 0 := by
    simpa only [a, NNReal.smul_def, Complex.real_smul] using h.2 z
  have hg' := mul_ne_zero ha hg
  rw [he] at hg'
  split at hg'
  next good =>
    let r := ∏ j ∈ T.erase i, u j (atPlace F X.G j g)
    rw [← Finset.mul_prod_erase T (fun j => u j (atPlace F X.G j g)) hi] at hg'
    have hr : r ≠ 0 := right_ne_zero_of_mul hg'
    let y := (awayPart i g).val
    have hy (x : Gv i) (j : Place F) (hj : j ≠ i) :
        atPlace F X.G j (ofPlace F X.G i x * y) = atPlace F X.G j g := by
      simp only [y, awayPart, map_mul, map_inv, atPlace_ofPlace_of_ne F X.G i j hj,
        inv_one, one_mul]
    refine ⟨y, a / r, fun x => ?_⟩
    have hgood : ∀ j ∉ T, atPlace F X.G j (ofPlace F X.G i x * y) ∈ sliceUnits X j := by
      intro j hj
      rw [hy x j (fun e => hj (e.symm ▸ hi))]
      exact good j hj
    have hp : (∏ j ∈ T.erase i, u j (atPlace F X.G j (ofPlace F X.G i x * y))) = r := by
      exact Finset.prod_congr rfl fun j hj => congrArg _ (hy x j (Finset.mem_erase.mp hj).1)
    rw [div_mul_eq_mul_div, he, ite_eq_left hgood, ← Finset.mul_prod_erase T
      (fun j => u j (atPlace F X.G j (ofPlace F X.G i x * y))) hi, hp, mul_div_cancel_right₀ _ hr]
    simp only [y, awayPart, map_mul, map_inv, atPlace_ofPlace_same, inv_mul_cancel, mul_one]
  next => exact (hg' rfl).elim

private theorem lift_compact (X : HeckeStage F) (i : NumberField.InfinitePlace F)
    (k : sliceCompact X i) : ∃ l : X.D.K, ofInfinite F X.G l.val = ofPlace F X.G (.inl i) k.val := by
  obtain ⟨x, hx, he⟩ := k.property
  exact ⟨⟨x,hx⟩, he⟩

theorem sliceBounds : SliceBoundsStatement := by
  intro F _ _ X _ D σ S₀ N b
  choose l hl using lift_compact (F := F) X
  let V (i : NumberField.InfinitePlace F) := b.coeff.map (LinearMap.funLeft ℂ ℂ (l i))
  let W (p : FinitePlace F) := b.level.comap
    ((finite F X.G).toMonoidHom.comp (ofPlace F X.G (.inr p)))
    ((finite F X.G).continuous.comp (continuous_ofPlace F X.G (.inr p)))
  refine ⟨fun i => (isClosedEmbedding_ofPlace F X.G (.inl i)).isCompact_preimage
    (X.D.compact.image (ofInfinite F X.G).continuous), V, W, ?_, ?_⟩
  · intro i
    have := b.finite
    unfold V
    infer_instance
  intro T f u hn hb h
  have hf := freeze hn h
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨y,c,hc⟩ := hf i hi
    rw [show u i = _ from funext hc]
    refine ⟨continuous_const.mul (f.property.1.1.1.comp
      ((continuous_ofPlace F X.G i).mul continuous_const)), ?_⟩
    obtain ⟨C, hC, h⟩ := f.property.1.2.1
    have hproj : Continuous (fun x => atPlace F X.G i (x * y⁻¹)) :=
      (atPlace F X.G i).continuous.comp (continuous_id.mul continuous_const)
    apply HasCompactSupport.of_support_subset_isCompact (hC.image hproj)
    intro x he
    obtain ⟨q, hq, z, hz⟩ := h _ (right_ne_zero_of_mul he)
    rw [show z.val = 1 from Subgroup.mem_bot.mp (D.central.le z.property), mul_one] at hz
    exact ⟨q, hq, by simp only [hz, mul_inv_cancel_right, atPlace_ofPlace_same]⟩
  · intro i hi x
    obtain ⟨y,c,hc⟩ := hf _ hi
    refine ⟨_, b.coeff.smul_mem c (hb.1 (ofPlace F X.G (.inl i) x * y)), ?_⟩
    funext k
    change c * f.val ((ofInfinite F X.G (l i k).val)⁻¹ * _) = _
    rw [hc, map_mul, map_inv, hl, mul_assoc]
  · intro p hp k hk x
    obtain ⟨y,c,hc⟩ := hf _ hp
    have he := hb.2.2.1 (finite F X.G (ofPlace F X.G (.inr p) k)) hk
      (ofPlace F X.G (.inr p) x * y)
    rw [ofFinite_finite_of_atPlace_inl (fun w =>
      atPlace_ofPlace_of_ne F X.G (.inr p) (.inl w) (by simp) k)] at he
    rw [hc, hc, map_mul, mul_assoc, he]

end Langlands.Endoscopy.GlobalPacket.Exhaustion
