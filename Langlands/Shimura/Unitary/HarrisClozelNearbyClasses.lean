import Langlands.Shimura.Unitary.HarrisClozelRegularSlice
import Langlands.Shimura.Unitary.HarrisClozelPadicNonvanishing

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open Filter Topology Set
namespace Langlands.Shimura.ClozelPadicPlace.RegularSlice
open Langlands.BaseChange Langlands.JacquetLanglands Langlands.TraceFormula
open Langlands.BaseChange.SigmaLiftCharacterIdentity (coefficients coefficients_conj continuous_coefficients)

variable {k E : Type} [Field k] [Field E] [Algebra k E] {n : ℕ}
local notation "G" => GeneralLinear n E
variable {σ : AlgebraInvolution k (Matrix (Fin n) (Fin n) E)}
local notation "θ" => σ.inverseUnits
local notation "N" => σ.twistedNorm

theorem fixed_iff {x : G} : θ x = x ↔ x ∈ σ.unitary := eq_comm

theorem norm_conj (σ : AlgebraInvolution k (Matrix (Fin n) (Fin n) E)) (d : G) :
    d⁻¹ * σ.twistedNorm d * d = σ.inverseUnits (σ.twistedNorm d) := by
  have h (x : G) : σ.inverseUnits (σ.inverseUnits x) = x := by
    change σ.units ((σ.units x⁻¹)⁻¹) = x
    rw [← σ.units_inv, inv_inv, σ.units_units]
  rw [AlgebraInvolution.twistedNorm, map_mul, h, inv_mul_cancel_left]

theorem norm_comm {d : G} (h : N d ∈ σ.unitary) : Commute d (N d) := by
  have he := (norm_conj σ d).trans (fixed_iff.mpr h)
  rw [mul_assoc, inv_mul_eq_iff_eq_mul] at he
  exact he.symm

theorem norm_mul {d t : G} (hd : N d ∈ σ.unitary) (ha : IsRegularSemisimple (N d))
    (ht : Commute t (N d)) (hu : t ∈ σ.unitary) : N (d * t) = N d * t ^ 2 := by
  have h : Commute t (θ d) := comm ha ht (by
    have he := (norm_comm hd).map θ
    rwa [fixed_iff.mpr hd] at he)
  rw [AlgebraInvolution.twistedNorm, map_mul, fixed_iff.mpr hu, mul_assoc d, ← mul_assoc t,
    h.eq, mul_assoc (θ d), ← mul_assoc d, ← pow_two]
  rfl

variable [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E] [CharZero E]
variable {Z : Type} {L : Filter Z} {a : GeneralLinear n E} (ha : IsRegularSemisimple a)
  (hu : a ∈ σ.unitary) (hc : Continuous (σ.inverseUnits : GeneralLinear n E → GeneralLinear n E))

include ha hu hc in
private theorem force_fixed {t d : Z → G} {d₀ : G} (hd₀ : Commute d₀ a)
    (ht : Tendsto t L (𝓝 1)) (hd : Tendsto d L (𝓝 d₀))
    (he : ∀ᶠ z in L, Commute (t z) a ∧ IsRegularSemisimple (a * t z ^ 2 : G) ∧
      (d z)⁻¹ * (a * t z ^ 2) * d z = θ (a * t z ^ 2)) :
    ∀ᶠ z in L, Commute (d z) a ∧ t z ∈ σ.unitary := by
  have hd' : Tendsto (fun z => d₀⁻¹ * d z) L (𝓝 1) := by
    simpa only [inv_mul_cancel] using (tendsto_const_nhds (x := d₀⁻¹)).mul hd
  have ht' : Tendsto (fun z => θ (t z)) L (𝓝 1) := by
    simpa only [map_one] using! (hc.tendsto 1).comp ht
  filter_upwards [hd'.eventually (small_conj ha), root_unique ht' ht, he]
    with z hsmall hroot h
  obtain ⟨htz, hr, hz⟩ := h
  let r := a * t z ^ 2
  have hra : Commute r a := (Commute.refl a).mul_left (htz.pow_left 2)
  have hθ : Commute (θ r) a := by
    simpa only [fixed_iff.mpr hu] using hra.map θ
  have hcr : Commute (d z * a * (d z)⁻¹) r := by
    have hh := hθ.symm.map (MulAut.conj (d z))
    change Commute (d z * a * (d z)⁻¹) (d z * θ r * (d z)⁻¹) at hh
    change (d z)⁻¹ * r * d z = θ r at hz
    rw [← hz, ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul, mul_inv_cancel_right] at hh
    exact hh
  have hca := comm hr hcr hra.symm
  have hca' : Commute ((d z)⁻¹ * a * d z) a := by
    have hh := hca.symm.map (MulAut.conj (d z)⁻¹)
    simp only [MulAut.conj_apply, inv_inv, ← mul_assoc, inv_mul_cancel, one_mul,
      inv_mul_cancel_right] at hh
    exact hh
  have hfix : Commute (d z) a := by
    rw [mul_inv_rev, inv_inv, mul_assoc _ d₀, mul_assoc, hd₀.eq,
      mul_assoc a, mul_inv_cancel_left, ← mul_assoc] at hsmall
    have hh := hsmall hca'
    simpa only [mul_inv_cancel_left] using hd₀.mul_left hh
  have hfixr : d z * (a * t z ^ 2) = (a * t z ^ 2) * d z := (comm ha hfix hra).eq
  rw [mul_assoc, ← hfixr, inv_mul_cancel_left, map_mul, fixed_iff.mpr hu, map_pow,
    mul_right_inj, pow_two, pow_two] at hz
  exact ⟨hfix, fixed_iff.mp (hroot hz.symm)⟩

include hc in
private theorem anti_root {p : Z → G} (hp : Tendsto p L (𝓝 1))
    (he : ∀ᶠ z in L, Commute (p z) a ∧ θ (p z) = (p z)⁻¹) :
    ∃ q : Z → G, Tendsto q L (𝓝 1) ∧
      ∀ᶠ z in L, q z * q z = p z ∧ Commute (q z) a ∧ θ (q z) = (q z)⁻¹ := by
  obtain ⟨q, hq, hq'⟩ := near_root hp
  have hθ : Tendsto (fun z => θ (q z)) L (𝓝 1) := by
    simpa only [map_one] using! (hc.tendsto 1).comp hq
  have hi : Tendsto (fun z => (q z)⁻¹) L (𝓝 1) := by simpa only [inv_one] using hq.inv
  have haq : Tendsto (fun z => a⁻¹ * q z * a) L (𝓝 1) := by
    simpa only [mul_one, inv_mul_cancel] using
      ((tendsto_const_nhds (x := a⁻¹)).mul hq).mul (tendsto_const_nhds (x := a))
  refine ⟨q, hq, ?_⟩
  filter_upwards [hq', he, root_unique hθ hi, root_unique haq hq] with z hqz hz h1 h2
  refine ⟨hqz, ?_, h1 ?_⟩
  · have hh : a⁻¹ * q z * a = q z := h2 (by
      rw [mul_assoc, ← mul_assoc a, ← mul_assoc a, mul_inv_cancel, one_mul, ← mul_assoc,
        mul_assoc a⁻¹, hqz, mul_assoc, hz.1.eq, inv_mul_cancel_left])
    rw [mul_assoc, inv_mul_eq_iff_eq_mul] at hh
    exact hh
  · rw [← map_mul, ← mul_inv_rev, hqz, hz.2]

include ha hu hc in
/-- Small unitary conjugators to the coefficient section. -/
theorem near_unitary {t x : Z → G} (ht : Tendsto t L (𝓝 1)) (hx : Tendsto x L (𝓝 a))
    (he : ∀ᶠ z in L, Commute (t z) a ∧ IsRegularSemisimple (a * t z ^ 2) ∧
      coefficients (a * t z ^ 2) = coefficients (x z) ∧ x z ∈ σ.unitary) :
    ∃ u : Z → G, Tendsto u L (𝓝 1) ∧ ∀ᶠ z in L, t z ∈ σ.unitary ∧ u z ∈ σ.unitary ∧
      (u z)⁻¹ * (a * t z ^ 2) * u z = x z := by
  let r (z : Z) := a * t z ^ 2
  have hr : Tendsto r L (𝓝 a) := by
    simpa only [one_pow, mul_one] using (tendsto_const_nhds (x := a)).mul (ht.pow 2)
  obtain ⟨g, hg, hg'⟩ := near_conj ha hr hx (he.mono fun _ h => h.2.2.1)
  have hθ : Tendsto (fun z => θ (g z)) L (𝓝 1) := by
    simpa only [map_one] using! (hc.tendsto 1).comp hg
  let p (z : Z) := g z * (θ (g z))⁻¹
  have hp : Tendsto p L (𝓝 1) := by simpa only [mul_inv_cancel] using hg.mul hθ.inv
  have hfix := force_fixed ha hu hc (Commute.one_left a) ht hp (by
    filter_upwards [he, hg'] with z hz hgz
    refine ⟨hz.1, hz.2.1, ?_⟩
    change (p z)⁻¹ * r z * p z = θ (r z)
    have hh := congrArg θ hgz
    rw [map_mul, map_mul, map_inv, fixed_iff.mpr hz.2.2.2, ← hgz] at hh
    calc
      _ = θ (g z) * ((g z)⁻¹ * r z * g z) * (θ (g z))⁻¹ := by unfold p; group
      _ = _ := by rw [← hh]; group)
  obtain ⟨q, hq, hq'⟩ := anti_root hc hp (a := a) (by
    filter_upwards [hfix] with z hz
    have hi : θ (θ (g z)) = g z := by
      change σ.units ((σ.units (g z)⁻¹)⁻¹) = g z
      rw [← σ.units_inv, inv_inv, σ.units_units]
    exact ⟨hz.1, by simp only [p, map_mul, map_inv, hi, mul_inv_rev, inv_inv]⟩)
  refine ⟨fun z => (q z)⁻¹ * g z, by simpa only [inv_mul_cancel] using hq.inv.mul hg, ?_⟩
  filter_upwards [hq', hfix, he, hg'] with z hqz hz hez hgz
  refine ⟨hz.2, fixed_iff.mp ?_, ?_⟩
  · rw [map_mul, map_inv, hqz.2.2, inv_inv, eq_inv_mul_iff_mul_eq, ← mul_assoc,
      hqz.1, show p z = g z * (θ (g z))⁻¹ from rfl, inv_mul_cancel_right]
  · have hcomm := comm ha hqz.2.1 ((Commute.refl a).mul_left (hez.1.pow_left 2))
    rw [mul_inv_rev, inv_inv, mul_assoc _ (q z), hcomm.eq, mul_assoc,
      mul_assoc, mul_inv_cancel_left]
    simpa only [r, mul_assoc] using hgz

include hc in
/-- Small twisted conjugators to the matching section above a unitary norm. -/
theorem near_twisted {δ : G} (hδ : IsRegularSemisimple (N δ)) (huδ : N δ ∈ σ.unitary)
    {t x : Z → G} (ht : Tendsto t L (𝓝 1)) (hx : Tendsto x L (𝓝 δ))
    (he : ∀ᶠ z in L, Commute (t z) (N δ) ∧ IsRegularSemisimple (N δ * t z ^ 2) ∧
      coefficients (N δ * t z ^ 2) = coefficients (N (x z))) :
    ∃ u : Z → G, Tendsto u L (𝓝 1) ∧ ∀ᶠ z in L, t z ∈ σ.unitary ∧
      twistedConj θ (u z) (δ * t z) = x z := by
  let r (z : Z) := N δ * t z ^ 2
  have hr : Tendsto r L (𝓝 (N δ)) := by
    simpa only [one_pow, mul_one] using (tendsto_const_nhds (x := N δ)).mul (ht.pow 2)
  have hn : Tendsto (fun z => N (x z)) L (𝓝 (N δ)) := hx.mul ((hc.tendsto δ).comp hx)
  obtain ⟨g, hg, hg'⟩ := near_conj hδ hr hn (he.mono fun _ h => h.2.2)
  let d (z : Z) := twistedConj θ (g z)⁻¹ (x z)
  have hd : Tendsto d L (𝓝 δ) := by
    have h : Continuous (fun p : G × G => twistedConj θ p.1⁻¹ p.2) :=
      (continuous_fst.inv.inv.mul continuous_snd).mul (hc.comp continuous_fst.inv)
    simpa only [inv_one, twistedConj_one] using! (h.tendsto (1,δ)).comp (hg.prodMk_nhds hx)
  have hnd : ∀ᶠ z in L, N (d z) = r z := by
    filter_upwards [hg'] with z hz
    change (g z)⁻¹ * r z * g z = N (x z) at hz
    unfold d
    rw [σ.twistedNorm_twistedConj, ← hz]; group
  have hfix := force_fixed hδ huδ hc (norm_comm huδ) ht hd (by
    filter_upwards [he, hnd] with z hz hz'
    refine ⟨hz.1, hz.2.1, ?_⟩
    simpa only [hz', r] using norm_conj σ (d z))
  let s (z : Z) := δ * t z
  have hs : Tendsto s L (𝓝 δ) := by simpa only [mul_one] using (tendsto_const_nhds (x := δ)).mul ht
  let p (z : Z) := (s z)⁻¹ * d z
  have hp : Tendsto p L (𝓝 1) := by simpa only [inv_mul_cancel] using hs.inv.mul hd
  have hsc : ∀ᶠ z in L, Commute (s z) (N δ) :=
    he.mono fun _ h => (norm_comm huδ).mul_left h.1
  obtain ⟨q, hq, hq'⟩ := anti_root hc hp (a := N δ) (by
    filter_upwards [hfix, he, hsc, hnd] with z hz hh hsz hdz
    have hpz : Commute (p z) (N δ) := hsz.inv_left.mul_left hz.1
    have hθ : Commute (θ (s z)) (N δ) := by
      simpa only [fixed_iff.mpr huδ] using hsz.map θ
    have hN : N (s z * p z) = N (s z) := by
      rw [show s z * p z = d z from mul_inv_cancel_left _ _, hdz]
      exact (norm_mul huδ hδ hh.1 hz.2).symm
    rw [AlgebraInvolution.twistedNorm, AlgebraInvolution.twistedNorm, map_mul,
      mul_assoc, mul_right_inj, ← mul_assoc, (comm hδ hpz hθ).eq, mul_assoc,
      mul_eq_left, mul_eq_one_iff_inv_eq] at hN
    exact ⟨hpz, hN.symm⟩)
  refine ⟨fun z => (q z)⁻¹ * g z, by simpa only [inv_mul_cancel] using hq.inv.mul hg, ?_⟩
  filter_upwards [hq', hfix, hsc] with z hqz hz hsz
  have hqs : twistedConj θ (q z)⁻¹ (s z) = d z := by
    rw [twistedConj_apply, inv_inv, map_inv, hqz.2.2, inv_inv, (comm hδ hqz.2.1 hsz).eq,
      mul_assoc, hqz.1]
    exact mul_inv_cancel_left _ _
  refine ⟨hz.2, ?_⟩
  change twistedConj θ _ (s z) = _
  rw [← twistedConj_mul, hqs]
  unfold d
  rw [twistedConj_mul, inv_mul_cancel, twistedConj_one]

end Langlands.Shimura.ClozelPadicPlace.RegularSlice
