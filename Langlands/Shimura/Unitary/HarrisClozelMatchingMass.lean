import Langlands.Shimura.Unitary.HarrisClozelLocalizedIntegral
import Langlands.Shimura.Unitary.HarrisClozelRegularSlice

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open MeasureTheory MeasureTheory.Measure Set
namespace Langlands.Shimura.ClozelPadicPlace.RegularSlice
open Langlands.QuotientIntegration Langlands.TraceFormula Langlands.JacquetLanglands
open Langlands.HarmonicAnalysis
attribute [local instance high] Langlands.BaseChange.leftQuotientMeasurableSpace
attribute [local instance] Langlands.BaseChange.leftQuotient_borelSpace

theorem conj_right {X : Type} [Group X] (g x : X) : IsConj x (g⁻¹ * x * g) :=
  isConj_iff.mpr ⟨g⁻¹, by rw [inv_inv]⟩

variable {k E : Type} [Field k] [Field E] [Algebra k E] {n : ℕ}
local notation "G" => GeneralLinear n E
variable {σ : AlgebraInvolution k (Matrix (Fin n) (Fin n) E)}
local notation "θ" => σ.inverseUnits
local notation "N" => σ.twistedNorm
local notation "U" => σ.unitary

theorem unitary_conj (g x : U) : IsConj (x : G) ((g⁻¹ * x * g : U) : G) :=
  conj_right (g : G) (x : G)

theorem norm_twist (g x : G) (σ : AlgebraInvolution k (Matrix (Fin n) (Fin n) E)) :
    IsConj (σ.twistedNorm x) (σ.twistedNorm (twistedConj σ.inverseUnits g x)) := by
  rw [σ.twistedNorm_twistedConj]; exact conj_right _ _

variable [TopologicalSpace E] [IsTopologicalRing E] [T2Space (GeneralLinear n E)]
variable [MeasurableSpace (GeneralLinear n E)] [BorelSpace (GeneralLinear n E)]
variable {μG : Measure (GeneralLinear n E)} [μG.IsHaarMeasure]
  {μU : Measure σ.unitary} [μU.IsHaarMeasure]
  {K : OpenSubgroup (GeneralLinear n E)} {L : OpenSubgroup σ.unitary}
  {γ : σ.unitary} {μγ : Measure (unitaryCentralizer σ γ)}

/-- The two stable sums agree when each test meets just one small orbit,
the small orbits correspond, and the compact subgroup integrals agree. -/
theorem match_mass (hc : Continuous (θ : G → G))
    (hK : IsCompact (K : Set G)) (hL : IsCompact (L : Set U))
    (y : G) (hKL : ∀ l : U, l ∈ L ↔ y * (l : G) * y⁻¹ ∈ K)
    (hγ : IsRegularSemisimple (γ : G)) (M : UnitaryStableClass σ μU γ μγ)
    (M' : TwistedStableClass σ μG γ μγ) (φ : SchwartzBruhat G) (f : SchwartzBruhat U)
    (r : U) (s : G) (hr : IsConj (γ : G) (r : G)) (hs : y⁻¹ * N s * y = (r : G))
    (hfu : ∀ u : U, IsConj (γ : G) (u : G) → f u ≠ 0 → ∃ l ∈ L, l⁻¹ * r * l = u)
    (hφ : ∀ x : G, IsConj (N x) (γ : G) → φ x ≠ 0 → ∃ k ∈ K, twistedConj θ k s = x)
    (he : (∫ l in (L : Set U), f (l⁻¹ * r * l) ∂μU) =
      ∫ k in (K : Set G), φ (twistedConj θ k s) ∂μG) :
    M.stableOrbitalIntegral f = M'.stableOrbitalIntegral φ := by
  obtain ⟨i, hi⟩ := M.exhaustive r hr
  obtain ⟨v, hv⟩ := isConj_iff.mp hi
  let u := v⁻¹
  have hu : twistedConj (MonoidHom.id U) u (M.representatives i) = r := by
    simpa only [u, twistedConj_apply, MonoidHom.id_apply, inv_inv] using hv
  have hsγ : IsConj (N s) (γ : G) := (conj_right y (N s)).trans (hs.symm ▸ hr.symm)
  obtain ⟨j, g, -, hg⟩ := M'.exhaustive s hsγ
  change twistedConj θ g (M'.representatives j) = s at hg
  let A := M.orbit i
  let B := M'.orbit j
  have hd : Pairwise fun i j => ¬ IsTwistedConjugate ⊤ (MonoidHom.id U)
      (M.representatives i) (M.representatives j) := by
    rintro i j h ⟨l, -, hl⟩
    exact M.distinct h (hl ▸ conj_right l (M.representatives i))
  let := A.rightInvariant
  let := B.rightInvariant
  let := B.haar
  have h1 := sum_mul_mass (d := M.representatives) («θ» := MonoidHom.id U) continuous_id
    (fun m => (M.orbit m).quotient) hd hu A.compatible hL f.continuous
    (fun m l => hfu _ ((M.stablyConjugate m).trans (unitary_conj l _)))
  have h2 := sum_mul_mass (d := M'.representatives) hc (fun m => (M'.orbit m).quotient) M'.distinct hg
    B.compatible hK φ.continuous (fun m k => hφ _ ((norm_twist k _ σ).symm.trans (M'.norm m)))
  obtain ⟨w, hw⟩ := isConj_iff.mp hsγ
  have hw' : w⁻¹ * (γ : G) * w = N s := by rw [← hw]; group
  have hcomm : ∀ x z : G, Commute x (γ : G) → Commute z (γ : G) → Commute x z :=
    fun _ _ => comm hγ
  have hma : ((u : G) * y⁻¹)⁻¹ * (M.representatives i : G) * ((u : G) * y⁻¹) =
      w⁻¹ * (γ : G) * w := by
    have hh : (u : G)⁻¹ * (M.representatives i : G) * (u : G) = (r : G) :=
      congrArg Subtype.val hu
    rw [hw', mul_inv_rev, inv_inv, mul_assoc y, mul_assoc y, ← mul_assoc _ (u : G), hh, ← hs]
    group
  have hmb : g⁻¹ * N (M'.representatives j) * g = w⁻¹ * (γ : G) * w := by
    rw [hw', ← σ.twistedNorm_twistedConj, hg]
  have hta := transport_mass (measurable_subtype_coe.comp measurable_subtype_coe)
    (measurable_subtype_coe.comp measurable_subtype_coe) A.transport hcomm (by
      intro h
      have hh : (h : U) ∈ twistedCentralizer (MonoidHom.id U) (M.representatives i) := h.property
      rw [twistedCentralizer_id, Subgroup.mem_centralizer_singleton_iff] at hh
      exact congrArg Subtype.val hh) hma K
  have htb := transport_mass measurable_subtype_coe
    (measurable_subtype_coe.comp measurable_subtype_coe) B.transport hcomm
    (fun h => ((σ.mem_twistedCentralizer_iff_norm _ _).mp h.property).1) hmb K
  have hm : A.centralizer {h | u⁻¹ * (h : U) * u ∈ L} =
      B.centralizer {h | g⁻¹ * (h : G) * g ∈ K} := by
    refine Eq.trans (congrArg A.centralizer ?_) (hta.trans htb.symm)
    ext h
    change u⁻¹ * (h : U) * u ∈ L ↔ ((u : G) * y⁻¹)⁻¹ * ((h : U) : G) * ((u : G) * y⁻¹) ∈ K
    rw [hKL, mul_inv_rev, inv_inv y]
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, mul_assoc]
  apply mul_left_cancel₀ (mass_ne_zero (τ := B.centralizer) hc hK g)
  rw [← hm]
  exact h1.trans (he.trans (by rw [hm]; exact h2.symm))

open Langlands.BaseChange.SigmaLiftCharacterIdentity (coefficients coefficients_conj continuous_coefficients)
open Filter _root_.Topology

omit [TopologicalSpace E] [IsTopologicalRing E] [T2Space (GeneralLinear n E)]
    [MeasurableSpace (GeneralLinear n E)] [BorelSpace (GeneralLinear n E)] in
theorem coeff_eq {x z : G} (h : IsConj x z) : coefficients x = coefficients z := by
  obtain ⟨g, rfl⟩ := isConj_iff.mp h
  simpa only [inv_inv] using (coefficients_conj g⁻¹ x).symm

omit [T2Space (GeneralLinear n E)] [μG.IsHaarMeasure] in
private theorem compact_average (hc : Continuous (θ : G → G)) (hK : IsCompact (K : Set G))
    (φ : SchwartzBruhat G) : IsLocallyConstant (fun s : G =>
      ∫ k in (K : Set G), φ (twistedConj θ k s) ∂μG) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro s
  have he : ∀ᶠ s' in 𝓝 s, ∀ k ∈ (K : Set G),
      φ (twistedConj θ k s') = φ (twistedConj θ k s) := by
    apply hK.eventually_forall_of_forall_eventually
    intro k _
    have ht : Continuous (fun p : G × G => twistedConj θ p.2 p.1) :=
      (continuous_snd.inv.mul continuous_fst).mul (hc.comp continuous_snd)
    have h1 := (φ.locallyConstant.comp_continuous ht).eventually_eq (s,k)
    have h2 := (φ.locallyConstant.comp_continuous
      (ht.comp (continuous_const (y := s) |>.prodMk (continuous_snd (X := G))))).eventually_eq (s,k)
    filter_upwards [h1, h2] with p hp hq
    exact hp.trans hq.symm
  filter_upwards [he] with s' hs'
  exact setIntegral_congr_fun K.isOpen.measurableSet hs'

/-- A compact open neighborhood in the unitary group saturated by the
chosen subgroup, with a matching section depending only on coefficients,
gives association for every test localized on the corresponding twisted side. -/
theorem transfer (hc : Continuous (θ : G → G))
    (hK : IsCompact (K : Set G)) (hL : IsCompact (L : Set U))
    (y : G) (hKL : ∀ l : U, l ∈ L ↔ y * (l : G) * y⁻¹ ∈ K)
    (s : (Fin n → E) → G) {W : Set U} (hWo : IsOpen W) (hWc : IsCompact W)
    (hWL : ∀ u ∈ W, ∀ l ∈ L, l⁻¹ * u * l ∈ W)
    (hs : ∀ u ∈ W, ContinuousAt s (coefficients (u : G)) ∧ ∃ r : U,
      y⁻¹ * N (s (coefficients (u : G))) * y = (r : G) ∧ ∃ l ∈ L, l⁻¹ * r * l = u)
    (φ : SchwartzBruhat G)
    (hφ : ∀ x, φ x ≠ 0 → (∃ r ∈ W, IsConj (N x) (r : G)) ∧
      ∃ k ∈ K, twistedConj θ k (s (coefficients (N x))) = x) :
    ∃ f : SchwartzBruhat U, IsAssociated σ μG μU φ f := by
  classical
  let I (d : G) := ∫ k in (K : Set G), φ (twistedConj θ k d) ∂μG
  let m : ℂ := (μU (L : Set U)).toReal
  let F (u : U) := I (s (coefficients (u : G))) / m
  have hfl : IsLocallyConstant (W.indicator F) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro u
    by_cases hu : u ∈ W
    · have hp : Tendsto (fun v : U => coefficients (v : G)) (𝓝 u) (𝓝 (coefficients (u : G))) :=
        (continuous_coefficients.comp continuous_subtype_val).tendsto _
      have hi : IsLocallyConstant I := compact_average hc hK φ
      have he := ((hs u hu).1.tendsto.comp hp).eventually (hi.eventually_eq _)
      filter_upwards [hWo.mem_nhds hu, he] with v hv hev
      rw [indicator_of_mem hu, indicator_of_mem hv]
      exact congrArg (· / m) hev
    · filter_upwards [hWc.isClosed.isOpen_compl.mem_nhds hu] with v hv
      rw [indicator_of_notMem hu, indicator_of_notMem hv]
  let f : SchwartzBruhat U := ⟨W.indicator F, hfl,
    HasCompactSupport.of_support_subset_isCompact hWc support_indicator_subset⟩
  have hf (u : U) (hu : f u ≠ 0) : u ∈ W := support_indicator_subset hu
  refine ⟨f, ?_⟩
  intro γ hγ μγ _ _ M
  by_cases h : ∃ u ∈ W, IsConj (γ : G) (u : G)
  · obtain ⟨u, hu, hgu⟩ := h
    obtain ⟨-, r, hr, l, hl, hlu⟩ := hs u hu
    have hrW : r ∈ W := by
      have hm := hWL u hu l⁻¹ (L.inv_mem hl)
      rwa [← hlu, inv_inv, mul_assoc l⁻¹, mul_inv_cancel_left, mul_inv_cancel_right] at hm
    have hgr := hgu.trans (hlu ▸ (unitary_conj l r).symm)
    let b := coefficients (u : G)
    have hsb : IsConj (N (s b)) (γ : G) :=
      (conj_right y (N (s b))).trans (hr.symm ▸ hgr.symm)
    refine ⟨fun hn => (hn _ hsb).elim, fun _ _ M' => ?_⟩
    refine match_mass hc hK hL y hKL hγ M M' φ f r (s b) hgr hr ?_ ?_ ?_
    · intro v hv hfv
      obtain ⟨-, r', hr', k, hk, hkv⟩ := hs v (hf v hfv)
      rw [coeff_eq (hv.symm.trans hgu), hr] at hr'
      exact ⟨k, hk, (Subtype.ext hr' : r = r').symm ▸ hkv⟩
    · intro x hx hfx
      have he := (hφ x hfx).2
      rwa [coeff_eq (hx.trans hgu)] at he
    · have hm : m ≠ 0 := Complex.ofReal_ne_zero.mpr
        (ENNReal.toReal_pos ((L.isOpen.measure_pos μU ⟨1, L.one_mem⟩).ne')
          hL.measure_lt_top.ne).ne'
      calc
        _ = ∫ _ in (L : Set U), (I (s b) / m) ∂μU := by
          refine setIntegral_congr_fun L.isOpen.measurableSet fun k hk => ?_
          change W.indicator F (k⁻¹ * r * k) = _
          rw [indicator_of_mem (hWL r hrW k hk)]
          unfold F
          rw [coeff_eq ((unitary_conj k r).symm.trans (hgr.symm.trans hgu))]
        _ = _ := by
          rw [setIntegral_const, Complex.real_smul]
          change m * (I (s b) / m) = I (s b)
          field_simp
  · have hfz : M.stableOrbitalIntegral f = 0 := by
      refine sum_zero (d := M.representatives) («θ» := MonoidHom.id U)
        (fun i => (M.orbit i).quotient) ?_
      intro i l
      by_contra hn
      exact h ⟨_, hf _ hn, (M.stablyConjugate i).trans (unitary_conj l _)⟩
    refine ⟨fun _ => hfz, fun _ _ M' => ?_⟩
    rw [hfz]
    symm
    refine sum_zero (d := M'.representatives) («θ» := θ) (fun i => (M'.orbit i).quotient) ?_
    intro i k
    by_contra hn
    obtain ⟨r, hr, hx⟩ := (hφ _ hn).1
    exact h ⟨r, hr, ((M'.norm i).symm.trans (norm_twist k _ σ)).trans hx⟩

end Langlands.Shimura.ClozelPadicPlace.RegularSlice
