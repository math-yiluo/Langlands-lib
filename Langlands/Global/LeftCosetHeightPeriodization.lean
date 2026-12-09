import Mathlib.Algebra.Group.Subgroup.Ker
import Langlands.Global.LeftCosetImageMajorant
import Langlands.Global.LeftCosetPeriodizationSquareIntegrable

/-!
# Height moments of nonnegative periodizations
-/

noncomputable section

open MeasureTheory Set Topology
open scoped ENNReal

namespace Langlands.Global.LeftCosetSpace

open EisensteinConstantTerm (AmbientCosets)

variable {G : Type*} [Group G]

/-- The infimum of a real height over a left orbit. -/
def orbitHeight (Γ : Subgroup G) (height : G → ℝ) (g : G) : ℝ :=
  ⨅ γ : Γ, height ((γ : G) * g)

theorem one_le_orbitHeight (Γ : Subgroup G) {height : G → ℝ}
    (hh : ∀ g, 1 ≤ height g) (g : G) : 1 ≤ orbitHeight Γ height g :=
  le_ciInf fun γ => hh ((γ : G) * g)

theorem orbitHeight_le (Γ : Subgroup G) {height : G → ℝ}
    (hh : ∀ g, 1 ≤ height g) (g : G) : orbitHeight Γ height g ≤ height g := by
  have hlower : BddBelow (range fun γ : Γ => height ((γ : G) * g)) := by
    exact ⟨1, Set.forall_mem_range.mpr fun γ => hh ((γ : G) * g)⟩
  unfold orbitHeight
  simpa using ciInf_le hlower (1 : Γ)

theorem orbitHeight_mul_left (Γ : Subgroup G) (height : G → ℝ) (γ : Γ) (g : G) :
    orbitHeight Γ height ((γ : G) * g) = orbitHeight Γ height g := by
  change sInf (range fun δ : Γ => height ((δ : G) * ((γ : G) * g))) =
    sInf (range fun δ : Γ => height ((δ : G) * g))
  congr 1
  ext x
  constructor
  · rintro ⟨δ, rfl⟩
    exact ⟨δ * γ, by simp [mul_assoc]⟩
  · rintro ⟨δ, rfl⟩
    exact ⟨δ * γ⁻¹, by simp [← mul_assoc]⟩

/-- Reindex an ambient periodization over the cosets in the domain of an injective lift. -/
theorem nonnegativePeriodization_map_range {R : Type*} [Group R] (s : R →* G)
    (hs : Function.Injective s) (P : Subgroup R) {f : G → ℝ≥0∞}
    (hf : ∀ l ∈ P.map s, ∀ g, f (l * g) = f g) (g : G) :
    nonnegativePeriodization (P.map s) s.range f g =
      ∑' c : Quotient (QuotientGroup.rightRel P), f (s c.out * g) := by
  let e := MonoidHom.ofInjective hs
  have hrel (a b : R) : QuotientGroup.rightRel P a b ↔
      QuotientGroup.rightRel ((P.map s).subgroupOf s.range) (e a) (e b) := by
    rw [QuotientGroup.rightRel_apply, QuotientGroup.rightRel_apply, Subgroup.mem_subgroupOf]
    change b * a⁻¹ ∈ P ↔ s b * (s a)⁻¹ ∈ P.map s
    rw [← map_inv, ← map_mul]
    exact ⟨fun h => ⟨_, h, rfl⟩, fun ⟨x, hx, heq⟩ => hs heq ▸ hx⟩
  let Q : Quotient (QuotientGroup.rightRel P) ≃ AmbientCosets s.range (P.map s) :=
    Quotient.congr e.toEquiv hrel
  unfold nonnegativePeriodization
  rw [← Q.tsum_eq]
  refine tsum_congr fun c => ?_
  have hc : Quotient.mk _ (e c.out) = Q c := by
    exact congrArg Q (Quotient.out_eq c)
  have hr : QuotientGroup.rightRel ((P.map s).subgroupOf s.range) (e c.out) (Q c).out :=
    Quotient.exact (hc.trans (Quotient.out_eq _).symm)
  rw [QuotientGroup.rightRel_apply, Subgroup.mem_subgroupOf] at hr
  have hmem : ((Q c).out : G) * (s c.out)⁻¹ ∈ P.map s :=
    hr
  rw [← hf _ hmem (s c.out * g), mul_assoc, inv_mul_cancel_left]

variable [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- A Borel set meeting every orbit contains a Borel fundamental domain. -/
theorem exists_measurable_fundamentalDomain_subset (Γ : Subgroup G)
    (hΓ : IsDiscrete (Γ : Set G)) {V : Set G} (hV : MeasurableSet V)
    (hcover : ∀ g : G, ∃ γ : Γ, (γ : G) * g ∈ V) :
    ∃ F : Set G, MeasurableSet F ∧ F ⊆ V ∧
      ∀ g : G, ∃! γ : Γ, (γ : G) * g ∈ F := by
  classical
  let : Countable Γ := countable_of_isDiscrete Γ hΓ
  have hlocal :=
    (isQuotientCoveringMap_mk Γ hΓ).isCoveringMap.isLocalHomeomorph.isLocallyInjective
  choose U hUo hxU hUi using hlocal
  obtain ⟨c, hc⟩ := isLindelof_univ.indexed_countable_subcover U hUo
    (fun g _ => mem_iUnion.mpr ⟨g, hxU g⟩)
  let W : ℕ → Set G := fun n => U (c n) ∩ V
  let F : Set G := ⋃ n, W n \ mk Γ ⁻¹' (⋃ m < n, mk Γ '' W m)
  have hmem (g : G) : g ∈ F ↔ ∃ n, g ∈ W n ∧ ∀ m < n, mk Γ g ∉ mk Γ '' W m := by
    simp only [F, mem_iUnion, mem_sdiff, mem_preimage, not_exists]
  have hmW (n : ℕ) : MeasurableSet (W n) := (hUo (c n)).measurableSet.inter hV
  refine ⟨F, MeasurableSet.iUnion (fun n => (hmW n).diff
    ((MeasurableSet.iUnion fun m => MeasurableSet.iUnion fun _ =>
      measurableSet_image_mk Γ (hmW m)).preimage (measurable_mk Γ))), ?_, ?_⟩
  · intro g hg
    obtain ⟨n, hn, _⟩ := (hmem g).mp hg
    exact hn.2
  · intro g
    have hex : ∃ n, mk Γ g ∈ mk Γ '' W n := by
      obtain ⟨γ, hγ⟩ := hcover g
      obtain ⟨n, hn⟩ := mem_iUnion.mp (hc (mem_univ ((γ : G) * g)))
      exact ⟨n, (γ : G) * g, ⟨hn, hγ⟩, mk_subgroup_mul Γ γ g⟩
    obtain ⟨y, hyW, hyq⟩ := Nat.find_spec hex
    let γ : Γ := ⟨y * g⁻¹, (mk_eq_mk_iff Γ g y).mp hyq.symm⟩
    have hγ : (γ : G) * g = y := by simp [γ, mul_assoc]
    refine ⟨γ, ?_, ?_⟩
    · change (γ : G) * g ∈ F
      rw [hγ, hmem]
      exact ⟨Nat.find hex, hyW, fun m hm => by rw [hyq]; exact Nat.find_min hex hm⟩
    · intro δ hδ
      obtain ⟨n, hnW, hnmin⟩ := (hmem ((δ : G) * g)).mp hδ
      have hδq := mk_subgroup_mul Γ δ g
      have hn : n = Nat.find hex := by
        apply le_antisymm
        · by_contra! hlt
          exact hnmin _ hlt ⟨y, hyW, hyq.trans hδq.symm⟩
        · exact Nat.find_min' hex ⟨(δ : G) * g, hnW, hδq⟩
      apply Subtype.ext
      apply mul_right_cancel (b := g)
      rw [hγ]
      exact hUi (c n) hnW.1 (hn.symm ▸ hyW).1 (hδq.trans hyq.symm)

theorem measurable_orbitHeight (Γ : Subgroup G) (hΓ : IsDiscrete (Γ : Set G))
    {height : G → ℝ} (hh : Measurable height) : Measurable (orbitHeight Γ height) := by
  let : Countable Γ := countable_of_isDiscrete Γ hΓ
  exact Measurable.iInf fun γ : Γ => hh.comp (measurable_const_mul (γ : G))

/-- The height on a suitable Borel fundamental domain is at most twice the orbit infimum. -/
theorem exists_fundamentalDomain_height_le (Γ : Subgroup G) (hΓ : IsDiscrete (Γ : Set G))
    (μ : Measure G) {height : G → ℝ} (hh : Measurable height) (h₁ : ∀ g, 1 ≤ height g) :
    ∃ F : Set G, MeasurableSet F ∧ IsFundamentalDomain Γ F μ ∧
      ∀ g ∈ F, height g ≤ 2 * orbitHeight Γ height g := by
  let V : Set G := {g | height g ≤ 2 * orbitHeight Γ height g}
  have hV : MeasurableSet V :=
    measurableSet_le hh (measurable_const.mul (measurable_orbitHeight Γ hΓ hh))
  have hcover (g : G) : ∃ γ : Γ, (γ : G) * g ∈ V := by
    have hlt : orbitHeight Γ height g < 2 * orbitHeight Γ height g := by
      linarith [one_le_orbitHeight Γ h₁ g]
    obtain ⟨γ, hγ⟩ := exists_lt_of_ciInf_lt hlt
    exact ⟨γ, by simpa only [V, mem_ofPred_eq, orbitHeight_mul_left] using hγ.le⟩
  obtain ⟨F, hF, hsub, huniq⟩ := exists_measurable_fundamentalDomain_subset Γ hΓ hV hcover
  exact ⟨F, hF, IsFundamentalDomain.mk' hF.nullMeasurableSet huniq, fun _ hg => hsub hg⟩

/-- On a single fundamental domain, every height moment of the periodization is bounded
by the unfolded orbit-height moment, with a factor of `2 ^ N` at degree `N`. -/
theorem exists_fundamentalDomain_lintegral_height (Λ Γ : Subgroup G) (hle : Λ ≤ Γ)
    (hΓ : IsDiscrete (Γ : Set G)) (μ : Measure G) [μ.IsMulLeftInvariant]
    {height : G → ℝ} (hh : Measurable height) (h₁ : ∀ g, 1 ≤ height g)
    {f : G → ℝ≥0∞} (hf : Measurable f) (hinv : ∀ l ∈ Λ, ∀ g, f (l * g) = f g) :
    ∃ F : Set G, IsFundamentalDomain Γ F μ ∧ ∀ N : ℕ,
      (∫⁻ g in F, ENNReal.ofReal (height g ^ N) * nonnegativePeriodization Λ Γ f g ∂μ) ≤
      (2 : ℝ≥0∞) ^ N *
        ∫⁻ q : LeftCosetSpace Λ, ENNReal.ofReal (orbitHeight Γ height q.out ^ N) * f q.out
          ∂discreteQuotientMeasure Λ (hΓ.mono hle) μ := by
  obtain ⟨F, hFm, hF, hbound⟩ := exists_fundamentalDomain_height_le Γ hΓ μ hh h₁
  refine ⟨F, hF, fun N => ?_⟩
  let w : G → ℝ≥0∞ := fun g => ENNReal.ofReal (orbitHeight Γ height g ^ N)
  have hwm : Measurable w := ((measurable_orbitHeight Γ hΓ hh).pow_const N).ennreal_ofReal
  have hw (γ : Γ) (g : G) : w ((γ : G) * g) = w g := by simp [w, orbitHeight_mul_left]
  let fN : G → ℝ≥0∞ := fun g => w g * f g
  have hfm : Measurable fN := hwm.mul hf
  have hfinv (l : G) (hl : l ∈ Λ) (g : G) : fN (l * g) = fN g := by
    change w (l * g) * f (l * g) = w g * f g
    rw [hw ⟨l, hle hl⟩ g, hinv l hl g]
  have hunfold := lintegral_nonnegativePeriodization_eq Λ Γ hle hΓ μ hfm hfinv
  rw [discreteQuotientMeasure_eq Γ hΓ μ hF, EisensteinConstantTerm.lintegral_out_eq Γ
    (measurable_nonnegativePeriodization Λ Γ hΓ hfm)
    (nonnegativePeriodization_mul_left Λ Γ hfinv)] at hunfold
  change _ ≤ (2 : ℝ≥0∞) ^ N * ∫⁻ q : LeftCosetSpace Λ, fN q.out
    ∂discreteQuotientMeasure Λ (hΓ.mono hle) μ
  rw [← hunfold, ← lintegral_const_mul _ (measurable_nonnegativePeriodization Λ Γ hΓ hfm)]
  apply setLIntegral_mono' hFm
  intro g hg
  have hsum : nonnegativePeriodization Λ Γ fN g =
      w g * nonnegativePeriodization Λ Γ f g := by
    simp only [nonnegativePeriodization, fN, hw, ENNReal.tsum_mul_left]
  rw [hsum, ← mul_assoc]
  apply mul_le_mul_left
  have hp := pow_le_pow_left₀ (zero_le_one.trans (h₁ g)) (hbound g hg) N
  simpa only [w, mul_pow, ENNReal.ofReal_mul (by positivity : 0 ≤ (2 : ℝ) ^ N),
    ENNReal.ofReal_pow (by norm_num : 0 ≤ (2 : ℝ)), ENNReal.ofReal_ofNat] using
    ENNReal.ofReal_le_ofReal hp

end Langlands.Global.LeftCosetSpace
