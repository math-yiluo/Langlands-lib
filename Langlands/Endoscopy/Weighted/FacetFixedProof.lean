import Langlands.Endoscopy.Weighted.FacetEndpointProof
import Langlands.Endoscopy.Weighted.FacetVertexProof
import Langlands.Endoscopy.Weighted.FacetNearbyProof
import Langlands.Endoscopy.Weighted.JointAction

/-! # Descent of upper endpoints to the fixed apartment -/

namespace Langlands.Endoscopy.Weighted.Facet

open Filter _root_.Topology Nonstandard

universe i x y r
variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k]
  {t : Transport R k} {e : ℕ} {v u : ToralPoint D ℚ} {d s : ℚ}

/-- Each side of a closed strip is preserved by averaging displacements. -/
private theorem cutClosure_mean {ι : Type*} [Fintype ι] [Nonempty ι] {x a : ℚ}
    (f : ι → ℚ) (h : ∀ i, CutClosure e x (a - f i)) :
    CutClosure e x (a - (Fintype.card ι : ℚ)⁻¹ * ∑ i, f i) := by
  have hn : 0 < (Fintype.card ι : ℚ) := by exact_mod_cast Fintype.card_pos
  intro z hz
  constructor
  · intro hzx
    rw [le_sub_comm, inv_mul_le_iff₀ hn]
    calc
      _ ≤ ∑ _i : ι, (a - z) := Finset.sum_le_sum fun i _ => le_sub_comm.mp ((h i z hz).1 hzx)
      _ = _ := by simp [mul_sub]
  · intro hxz
    rw [sub_le_comm, le_inv_mul_iff₀ hn]
    calc
      _ = ∑ _i : ι, (a - z) := by simp [mul_sub]
      _ ≤ _ := Finset.sum_le_sum fun i _ => sub_le_comm.mp ((h i z hz).2 hxz)

/-- Translate by the negative grid shift at the permuted root. -/
private theorem cutClosure_weight (hv : t.Position v) (ht : t.Grid e)
    (h : CellClosure (cuts R) e (v,d) (u,s)) (τ : TameOperator k) (a : R) :
    CutClosure e (d - v (D.datum.root a))
      (s - v (D.datum.root a) - (u - v) (t.weight τ (D.datum.root a))) := by
  have hn : OnGrid e (-t.shift τ a) := by
    simpa using (show OnGrid e 0 from ⟨0, by simp⟩).sub (ht.1 τ a)
  have hc : CutClosure e (rootDepth v d (t.index τ a)) (rootDepth u s (t.index τ a)) :=
    h (some (t.index τ a))
  replace hc := hc.translate hn
  rw [hv.rootDepth_index, add_neg_cancel_right] at hc
  rw [t.root, LinearMap.sub_apply]
  unfold rootDepth at hc
  convert hc using 1
  linarith only [hv τ a]

/-- Average the displacement from the initial point over the weight image.
The depth and all closed inequalities are preserved. -/
private theorem fixed_of_split {N : ℕ} (hg : WaldspurgerGood N (ringChar k))
    (hr : Module.finrank ℤ D.X ≤ N) (ht : t.Grid e) (hv : t.Admissible v d)
    (hu : TamePoint (ringChar k) u) (hs : ¬ ringChar k ∣ s.den)
    (hc : CellClosure (cuts R) e (v,d) (u,s)) :
    ∃ w, t.Admissible w s ∧ CellClosure (cuts R) e (v,d) (w,s) := by
  classical
  obtain ⟨H, hH, hfin⟩ := ht.2
  let := Fintype.ofFinite H
  have hn : ¬ ringChar k ∣ Fintype.card H := by
    rw [← Nat.card_eq_fintype_card]
    exact not_dvd_card_of_lattice hg.1 ((Nat.add_le_add_right hr 2).trans hg.2.1)
      H.subtype Subtype.val_injective
  let m : ToralPoint D ℚ := (Fintype.card H : ℚ)⁻¹ •
    ∑ g : H, (u - v).comp g.val.toLinearMap
  have hm (χ : D.X) : m χ = (Fintype.card H : ℚ)⁻¹ * ∑ g : H, (u - v) (g.val χ) := by
    simp [m, LinearMap.sum_apply]
  have hinv (τ : TameOperator k) (χ : D.X) : m (t.weight τ χ) = m χ := by
    let g : H := ⟨t.weight τ, show t.weight τ ∈ (H : Set _) by rw [hH]; exact ⟨τ, rfl⟩⟩
    rw [hm, hm]
    congr 1
    exact Equiv.sum_comp (Equiv.mulRight g) (fun h : H => (u - v) (h.val χ))
  refine ⟨v + m, ⟨?_, ?_, hs⟩, ?_⟩
  · intro τ a
    rw [LinearMap.add_apply, LinearMap.add_apply, ← t.root, hinv, t.root,
      add_right_comm, hv.1 τ a]
  · intro χ
    rw [LinearMap.add_apply, hm]
    apply primeDen_add hg.1 (hv.2.1 χ)
    apply primeDen_mul hg.1 (primeDen_inv_nat hn)
    apply primeDen_sum hg.1
    intro g _
    exact primeDen_sub hg.1 (hu _) (hv.2.1 _)
  · rintro (_ | a)
    · exact hc none
    · rw [cuts_some, cuts_some, LinearMap.add_apply, hm, ← sub_sub]
      apply cutClosure_mean
      intro g
      have hg' : g.val ∈ Set.range t.weight := hH ▸ g.property
      obtain ⟨τ, hτ⟩ := hg'
      rw [← hτ]
      exact cutClosure_weight hv.1 ht hc τ a

/-- A positive weight on the original value keeps every strict comparison. -/
private theorem cutClosure_mix {x y δ : ℚ} (h : CutClosure e x y) (hd : 0 < δ) (hd' : δ < 1) :
    CutClosure e x (δ * x + (1 - δ) * y) ∧ CutClosure e (δ * x + (1 - δ) * y) x := by
  have hp := sub_pos.mpr hd'
  constructor <;> intro z hz <;> constructor <;> intro hle
  · linarith only [mul_le_mul_of_nonneg_left hle hd.le,
      mul_le_mul_of_nonneg_left ((h z hz).1 hle) hp.le]
  · linarith only [mul_le_mul_of_nonneg_left hle hd.le,
      mul_le_mul_of_nonneg_left ((h z hz).2 hle) hp.le]
  · by_contra! hlt
    linarith only [hle, mul_lt_mul_of_pos_left hlt hd,
      mul_le_mul_of_nonneg_left ((h z hz).2 hlt.le) hp.le]
  · by_contra! hlt
    linarith only [hle, mul_lt_mul_of_pos_left hlt hd,
      mul_le_mul_of_nonneg_left ((h z hz).1 hlt.le) hp.le]

private theorem approximate [Finite k] (hv : t.Admissible v d) (hu : t.Admissible u s)
    (hc : CellClosure (cuts R) e (v,d) (u,s)) (b : ℚ) (hb : b < s) :
    ∃ w a, t.Admissible w a ∧ SameCell (cuts R) e (v,d) (w,a) ∧ b < a := by
  have hp := CharP.prime_ringChar k
  have hl : Tendsto (fun δ : ℚ => δ * d + (1 - δ) * s) (𝓝 0) (𝓝 s) := by
    simpa using (show Continuous (fun δ : ℚ => δ * d + (1 - δ) * s) by fun_prop).tendsto 0
  obtain ⟨δ, hd, hδ, hd', ha⟩ := exists_pos_primeDen hp
    ((gt_mem_nhds zero_lt_one : ∀ᶠ δ in 𝓝 (0 : ℚ), δ < 1).and (hl.eventually_const_lt hb))
  have hδ' := primeDen_sub hp (a := 1) (by simpa using hp.not_dvd_one) hδ
  refine ⟨δ • v + (1 - δ) • u, δ * d + (1 - δ) * s, ⟨?_, ?_, ?_⟩, ?_, ha⟩
  · intro τ a
    simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    linear_combination δ * hv.1 τ a + (1 - δ) * hu.1 τ a
  · intro χ
    exact primeDen_add hp (primeDen_mul hp hδ (hv.2.1 χ)) (primeDen_mul hp hδ' (hu.2.1 χ))
  · exact primeDen_add hp (primeDen_mul hp hδ hv.2.2) (primeDen_mul hp hδ' hu.2.2)
  · change SameCell (cuts R) e (v,d) (δ • (v,d) + (1 - δ) • (u,s))
    constructor <;> intro j <;> rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    · exact (cutClosure_mix (hc j) hd hd').1
    · exact (cutClosure_mix (hc j) hd hd').2

/-- Maximize depth before descent, then approach the fixed maximum through
admissible points in the starting cell. -/
theorem fixedEndpoint : FixedEndpointStatement.{i,x,y,r} := by
  intro D R e he
  obtain ⟨L, hL, hmax⟩ := endpointGrid (cuts R) none
  refine ⟨L * e, Nat.mul_pos hL he, ?_⟩
  intro k _ _ N hg hr hp t ht v d hv
  obtain ⟨⟨z,s⟩, hc, hver, hs, hbound, _⟩ := hmax e he (v,d)
  obtain ⟨hs', u, hu, heq⟩ := tameVertex hg hr he hp R z s hver
  have hc' : CellClosure (cuts R) e (v,d) (u,s) := by
    rintro (_ | a)
    · exact hc none
    · rw [cuts_some, cuts_some, heq]
      exact hc (some a)
  obtain ⟨w, hw, hcw⟩ := fixed_of_split hg hr ht hv hu hs' hc'
  exact ⟨w, s, ⟨hw, hbound _ (CellClosure.refl _ _ _), hcw,
    fun w' b => hbound (w',b), approximate hv hw hcw⟩, hs⟩

/-- Fixed upper endpoints and small steps along invariant cocharacters. -/
theorem fixedGeometry : FixedGeometryStatement.{i,x,y,r} :=
  ⟨fixedEndpoint, nearbyStep⟩

end Langlands.Endoscopy.Weighted.Facet
