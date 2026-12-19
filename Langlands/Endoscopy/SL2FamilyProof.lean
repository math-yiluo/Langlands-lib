import Langlands.Endoscopy.SL2Family
import Langlands.Endoscopy.SL2TestModel
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # Holomorphic families of SL₂ sections and their chart expansions -/

noncomputable section

open Langlands.HarmonicAnalysis Langlands.GroupScheme.SplitExistence Filter
open scoped Topology

namespace Langlands.Endoscopy.SL2

universe u

variable {F : Type u} [Field F]

/-- Right translation by an upper unipotent moves along the chart. -/
theorem chart_mul_upper (b t : F) : chart b * sl2Upper t = chart (b + t) := by
  apply Subtype.ext
  change ((chart b * sl2Upper t : G F) : Matrix (Fin 2) (Fin 2) F) = _
  rw [Matrix.SpecialLinearGroup.coe_mul, chart_matrix, chart_matrix]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sl2Upper, Matrix.mul_apply, Fin.sum_univ_two, add_comm]

/-- Away from the origin, the chart is upper triangular times a lower unipotent. -/
theorem chart_eq_lower (b : F) (hb : b ≠ 0) :
    chart b = sl2Diag (Units.mk0 b hb)⁻¹ * sl2Upper (-b) * sl2Lower b⁻¹ := by
  apply Subtype.ext
  change ((chart b : G F) : Matrix (Fin 2) (Fin 2) F) =
    ((sl2Diag (Units.mk0 b hb)⁻¹ * sl2Upper (-b) * sl2Lower b⁻¹ : G F) :
      Matrix (Fin 2) (Fin 2) F)
  rw [chart_matrix, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sl2Diag, sl2Upper, sl2Lower, Matrix.mul_apply, Fin.sum_univ_two, hb]

private theorem upper_zero : sl2Upper (0 : F) = 1 := by
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [sl2Upper]

private theorem lower_zero : sl2Lower (0 : F) = 1 := by
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [sl2Lower]

variable [TopologicalSpace F]

private theorem continuous_upper_entry [IsTopologicalRing F] :
    Continuous (sl2Upper (R := F)) := by
  apply continuous_induced_rng.mpr
  apply continuous_matrix
  intro i j
  change Continuous (fun a : F => (sl2Upper a).val i j)
  fin_cases i <;> fin_cases j <;> simp [sl2Upper] <;> fun_prop

private theorem continuous_lower_entry [IsTopologicalRing F] :
    Continuous (sl2Lower (R := F)) := by
  apply continuous_induced_rng.mpr
  apply continuous_matrix
  intro i j
  change Continuous (fun a : F => (sl2Lower a).val i j)
  fin_cases i <;> fin_cases j <;> simp [sl2Lower] <;> fun_prop

/-- A function on `SL₂` invariant under an open subgroup on the right is locally
constant along the chart. -/
private theorem chart_locallyConstant [IsTopologicalRing F] {Y : Type*}
    (K : OpenSubgroup (G F)) (Ψ : G F → Y) (hΨ : ∀ (k : K) (g : G F), Ψ (g * k.val) = Ψ g) :
    IsLocallyConstant (fun b => Ψ (chart b)) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro b
  have ht : Tendsto (fun b' => sl2Upper (b' - b)) (𝓝 b) (𝓝 1) := by
    have hcont : Continuous (fun b' : F => sl2Upper (b' - b)) :=
      continuous_upper_entry.comp (continuous_id.sub continuous_const)
    simpa [upper_zero] using hcont.tendsto b
  filter_upwards [ht.eventually K.mem_nhds_one] with b' hb'
  have hc : chart b' = chart b * sl2Upper (b' - b) := by
    rw [chart_mul_upper]
    congr 1
    ring
  rw [hc]
  exact hΨ ⟨_, hb'⟩ (chart b)

variable [ValuativeRel F] [IsNonarchimedeanLocalField F]

/-- Inversion maps the complement of a large compact ball into any neighbourhood of zero. -/
private theorem exists_compact_inv_mem {V : Set F} (hV : V ∈ 𝓝 (0 : F)) :
    ∃ C : Set F, IsCompact C ∧ ∀ b ∉ C, b ≠ 0 ∧ b⁻¹ ∈ V := by
  obtain ⟨γ, hγ, hγV⟩ := (IsValuativeTopology.hasBasis_nhds_zero' F).mem_iff.mp hV
  refine ⟨{x | ValuativeRel.valuation F x ≤ γ⁻¹},
    IsNonarchimedeanLocalField.isCompact_closedBall F γ⁻¹, fun b hb => ?_⟩
  have hb' : γ⁻¹ < ValuativeRel.valuation F b := lt_of_not_ge hb
  have hb0 : b ≠ 0 := by
    rintro rfl
    simp at hb'
  refine ⟨hb0, hγV ?_⟩
  change ValuativeRel.valuation F b⁻¹ < γ
  rw [map_inv₀]
  exact inv_lt_of_inv_lt₀ (zero_lt_iff.mpr hγ) hb'

private theorem lower_mem_nhds (K : OpenSubgroup (G F)) :
    sl2Lower ⁻¹' (K : Set (G F)) ∈ 𝓝 (0 : F) := by
  apply (K.isOpen.preimage continuous_lower_entry).mem_nhds
  change sl2Lower (0 : F) ∈ K
  rw [lower_zero]
  exact K.one_mem

variable (χ : Quasicharacter F)

/-- A covariant function invariant under `K` and vanishing at the identity vanishes on
the chart wherever the inverse coordinate lies in the lower unipotents of `K`. -/
private theorem chart_vanish {s : ℂ} {f : G F → ℂ}
    (hcov : ∀ (a : Fˣ) (b : F) (g : G F), f (sl2Diag a * sl2Upper b * g) =
      (χ a : ℂ) * TateRecovery.absPower a (s + 1) * f g)
    (K : OpenSubgroup (G F)) (hK : ∀ (k : K) (g : G F), f (g * k.val) = f g) (h1 : f 1 = 0)
    {b : F} (hb : b ≠ 0) (hl : sl2Lower b⁻¹ ∈ K) : f (chart b) = 0 := by
  have h : f (sl2Lower b⁻¹) = 0 := by
    have := hK ⟨_, hl⟩ 1
    rw [one_mul] at this
    exact this.trans h1
  rw [chart_eq_lower b hb, hcov, h, mul_zero]

/-- Statement (1): a section vanishing at the identity is a chart test. -/
private theorem exists_test_of_vanishing {s : ℂ} {f : G F → ℂ} (hf : IsSection χ s f)
    (h1 : f 1 = 0) : ∃ φ : SchwartzBruhat F, f = test χ s φ := by
  obtain ⟨hc, K, hK⟩ := (isSection_iff χ s f).mp hf
  obtain ⟨C, hC, hCv⟩ := exists_compact_inv_mem (lower_mem_nhds K)
  let φ : SchwartzBruhat F := ⟨fun b => f (chart b),
    show IsLocallyConstant (fun b => f (chart b)) ∧ HasCompactSupport (fun b => f (chart b)) from
      ⟨chart_locallyConstant K f hK, HasCompactSupport.intro hC fun b hb =>
        chart_vanish χ hc K hK h1 (hCv b hb).1 (hCv b hb).2⟩⟩
  exact ⟨φ, ((testModel F χ s).2 φ).2.2 f hf fun b => rfl⟩

private theorem absPower_succ (x : Fˣ) (s : ℂ) :
    TateRecovery.absPower x (s + 1) =
      TateRecovery.absPower x (0 + 1) * TateRecovery.absPower x s := by
  simp only [TateRecovery.absPower, ← Complex.exp_add]
  congr 1
  ring

private theorem absPower_eq_of_eq_one {x y : Fˣ}
    (h : TateRecovery.absPower x 1 = TateRecovery.absPower y 1) (s : ℂ) :
    TateRecovery.absPower x s = TateRecovery.absPower y s := by
  simp only [TateRecovery.absPower, one_mul] at h ⊢
  rw [← Complex.ofReal_exp, ← Complex.ofReal_exp, Complex.ofReal_inj] at h
  rw [Real.exp_injective h]

private theorem test_eq_mul (φ : SchwartzBruhat F) (s : ℂ) (g : G F) (hc : g 1 0 ≠ 0) :
    test χ s φ g = test χ 0 φ g * TateRecovery.absPower (Units.mk0 (g 1 0) hc)⁻¹ s := by
  simp only [test, dite_eq_right hc]
  rw [absPower_succ]
  ring

private theorem test_eq_zero (φ : SchwartzBruhat F) (s : ℂ) (g : G F)
    (h : test χ 0 φ g = 0) : test χ s φ g = 0 := by
  by_cases hc : g 1 0 = 0
  · simp [test, hc]
  · rw [test_eq_mul χ φ s g hc, h, zero_mul]

private theorem test_analytic (φ : SchwartzBruhat F) (g : G F) :
    AnalyticOnNhd ℂ (fun s => test χ s φ g) Set.univ := by
  by_cases hc : g 1 0 = 0
  · have h : (fun s => test χ s φ g) = fun _ => 0 := funext fun s => by simp [test, hc]
    rw [h]
    exact analyticOnNhd_const
  · have h : (fun s => test χ s φ g) =
        fun s => test χ 0 φ g * TateRecovery.absPower (Units.mk0 (g 1 0) hc)⁻¹ s :=
      funext fun s => test_eq_mul χ φ s g hc
    rw [h]
    simp only [TateRecovery.absPower]
    exact analyticOnNhd_const.mul (analyticOnNhd_id.mul analyticOnNhd_const).cexp

/-- The stabilizers of the tests at `s = 0` and `s = 1` fix the tests at every `s`. -/
private theorem test_common_stabilizer (φ : SchwartzBruhat F) :
    ∃ K : OpenSubgroup (G F), ∀ s (k : K) g, test χ s φ (g * k.val) = test χ s φ g := by
  obtain ⟨-, K₀, h₀⟩ := (isSection_iff χ 0 _).mp (test_isSection χ 0 φ)
  obtain ⟨-, K₁, h₁⟩ := (isSection_iff χ 1 _).mp (test_isSection χ 1 φ)
  refine ⟨K₀ ⊓ K₁, fun s k g => ?_⟩
  have hk₀ : test χ 0 φ (g * k.val) = test χ 0 φ g :=
    h₀ ⟨k.val, (OpenSubgroup.mem_inf.mp k.property).1⟩ g
  have hk₁ : test χ 1 φ (g * k.val) = test χ 1 φ g :=
    h₁ ⟨k.val, (OpenSubgroup.mem_inf.mp k.property).2⟩ g
  by_cases hg : test χ 0 φ g = 0
  · rw [test_eq_zero χ φ s g hg, test_eq_zero χ φ s _ (hk₀.trans hg)]
  · have hc : g 1 0 ≠ 0 := fun h => hg (by simp [test, h])
    have hc' : (g * k.val) 1 0 ≠ 0 := fun h => hg (by rw [← hk₀]; simp [test, h])
    rw [test_eq_mul χ φ 1 g hc, test_eq_mul χ φ 1 _ hc', hk₀] at hk₁
    have habs := absPower_eq_of_eq_one (mul_left_cancel₀ hg hk₁) s
    rw [test_eq_mul χ φ s g hc, test_eq_mul χ φ s _ hc', hk₀, habs]

/-- Statement (2): the chart tests form a family. -/
private theorem isFamily_test (φ : SchwartzBruhat F) : IsFamily χ (fun s => test χ s φ) :=
  ⟨fun s => test_isSection χ s φ, fun g => test_analytic χ φ g, test_common_stabilizer χ φ⟩

private theorem isSection_translate {s : ℂ} {f : G F → ℂ} (hf : IsSection χ s f) (h : G F) :
    IsSection χ s (fun g => f (g * h)) := by
  obtain ⟨hc, K, hK⟩ := (isSection_iff χ s f).mp hf
  let K' : OpenSubgroup (G F) := OpenSubgroup.comap (MulAut.conj h⁻¹).toMonoidHom
    (by change Continuous fun k => h⁻¹ * k * h⁻¹⁻¹; fun_prop) K
  refine (isSection_iff χ s _).mpr ⟨fun a b g => ?_, K', fun k g => ?_⟩
  · simpa only [mul_assoc] using hc a b (g * h)
  · have hk : h⁻¹ * k.val * h ∈ K := by
      have := (OpenSubgroup.mem_comap).mp k.property
      simpa using this
    calc f (g * k.val * h) = f (g * h * (h⁻¹ * k.val * h)) := by group
      _ = f (g * h) := hK ⟨_, hk⟩ (g * h)

/-- Statement (4): right translation preserves families. -/
private theorem isFamily_translate {f : ℂ → G F → ℂ} (hf : IsFamily χ f) (h : G F) :
    IsFamily χ (fun s g => f s (g * h)) := by
  obtain ⟨hs, ha, K, hK⟩ := hf
  let K' : OpenSubgroup (G F) := OpenSubgroup.comap (MulAut.conj h⁻¹).toMonoidHom
    (by change Continuous fun k => h⁻¹ * k * h⁻¹⁻¹; fun_prop) K
  refine ⟨fun s => isSection_translate χ (hs s) h, fun g => ha (g * h), K', fun s k g => ?_⟩
  have hk : h⁻¹ * k.val * h ∈ K := by
    have := (OpenSubgroup.mem_comap).mp k.property
    simpa using this
  calc f s (g * k.val * h) = f s (g * h * (h⁻¹ * k.val * h)) := by group
    _ = f s (g * h) := hK s ⟨_, hk⟩ (g * h)

private theorem isSection_add_smul {s : ℂ} {f f' : G F → ℂ} (hf : IsSection χ s f)
    (hf' : IsSection χ s f') (c : ℂ) : IsSection χ s (fun g => f g + c * f' g) := by
  obtain ⟨hc, K, hK⟩ := (isSection_iff χ s f).mp hf
  obtain ⟨hc', K', hK'⟩ := (isSection_iff χ s f').mp hf'
  refine (isSection_iff χ s _).mpr ⟨fun a b g => ?_, K ⊓ K', fun k g => ?_⟩
  · rw [hc, hc']
    ring
  · have h1 : f (g * k.val) = f g := hK ⟨k.val, (OpenSubgroup.mem_inf.mp k.property).1⟩ g
    have h2 : f' (g * k.val) = f' g := hK' ⟨k.val, (OpenSubgroup.mem_inf.mp k.property).2⟩ g
    simp only [h1, h2]

private theorem isFamily_add_smul {f f' : ℂ → G F → ℂ} (hf : IsFamily χ f)
    (hf' : IsFamily χ f') (c : ℂ) : IsFamily χ (fun s g => f s g + c * f' s g) := by
  obtain ⟨hs, ha, K, hK⟩ := hf
  obtain ⟨hs', ha', K', hK'⟩ := hf'
  refine ⟨fun s => isSection_add_smul χ (hs s) (hs' s) c,
    fun g => (ha g).add (analyticOnNhd_const.mul (ha' g)), K ⊓ K', fun s k g => ?_⟩
  have h1 : f s (g * k.val) = f s g := hK s ⟨k.val, (OpenSubgroup.mem_inf.mp k.property).1⟩ g
  have h2 : f' s (g * k.val) = f' s g := hK' s ⟨k.val, (OpenSubgroup.mem_inf.mp k.property).2⟩ g
  simp only [h1, h2]

private theorem isClopen_integers : IsClopen {x : F | ValuativeRel.valuation F x ≤ 1} := by
  constructor
  · rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro x hx
    have hx' : 1 < ValuativeRel.valuation F x := lt_of_not_ge hx
    rw [IsValuativeTopology.mem_nhds_iff']
    refine ⟨Units.mk0 _ (zero_lt_one.trans hx').ne', fun z hz => ?_⟩
    have hz' : ValuativeRel.valuation F (z - x) < ValuativeRel.valuation F x := hz
    have hv : ValuativeRel.valuation F z = ValuativeRel.valuation F x := by
      have := Valuation.map_add_eq_of_lt_right (ValuativeRel.valuation F) hz'
      rwa [sub_add_cancel] at this
    change ¬ ValuativeRel.valuation F z ≤ 1
    rw [hv]
    exact not_le.mpr hx'
  · rw [isOpen_iff_mem_nhds]
    intro x hx
    rw [IsValuativeTopology.mem_nhds_iff']
    refine ⟨1, fun z hz => ?_⟩
    have hz' : ValuativeRel.valuation F (z - x) < 1 := hz
    change ValuativeRel.valuation F z ≤ 1
    rw [← sub_add_cancel z x]
    exact Valuation.map_add_le _ hz'.le hx

/-- The indicator of the valuation ring, a test with value one at the origin. -/
private def integerTest : SchwartzBruhat F := by
  classical
  exact ⟨fun x => if ValuativeRel.valuation F x ≤ 1 then 1 else 0,
    show IsLocallyConstant (fun x : F => if ValuativeRel.valuation F x ≤ 1 then (1 : ℂ) else 0) ∧
      HasCompactSupport (fun x : F => if ValuativeRel.valuation F x ≤ 1 then (1 : ℂ) else 0) from
    ⟨by
      rw [IsLocallyConstant.iff_eventually_eq]
      intro x
      by_cases hx : ValuativeRel.valuation F x ≤ 1
      · filter_upwards [isClopen_integers.isOpen.mem_nhds hx] with y hy
        have hy' : ValuativeRel.valuation F y ≤ 1 := hy
        simp [hx, hy']
      · filter_upwards [isClopen_integers.isClosed.isOpen_compl.mem_nhds hx] with y hy
        have hy' : ¬ ValuativeRel.valuation F y ≤ 1 := hy
        simp [hx, hy'],
    HasCompactSupport.intro (IsNonarchimedeanLocalField.isCompact_closedBall F 1)
      fun x hx => by simp only [ite_eq_right_iff]; exact fun h => absurd h hx⟩⟩

private theorem integerTest_zero : (integerTest : SchwartzBruhat F) 0 = 1 := by
  classical
  change (if ValuativeRel.valuation F (0 : F) ≤ 1 then (1 : ℂ) else 0) = 1
  simp

/-- Statement (3): every section lies in a family. -/
private theorem exists_family {s₀ : ℂ} {v : G F → ℂ} (hv : IsSection χ s₀ v) :
    ∃ f : ℂ → G F → ℂ, IsFamily χ f ∧ f s₀ = v := by
  let t : ℂ → G F → ℂ := fun s g => test χ s integerTest (g * chart 0)
  have ht : IsFamily χ t := isFamily_translate χ (isFamily_test χ integerTest) (chart 0)
  have ht1 : ∀ s, t s 1 = 1 := fun s => by
    simp only [t, one_mul, test_chart, integerTest_zero]
  obtain ⟨ψ, hψ⟩ := exists_test_of_vanishing χ (isSection_add_smul χ hv (ht.1 s₀) (-v 1))
    (by simp [ht1])
  refine ⟨fun s g => test χ s ψ g + v 1 * t s g,
    isFamily_add_smul χ (isFamily_test χ ψ) ht (v 1), ?_⟩
  funext g
  have h := congrFun hψ g
  simp only at h ⊢
  rw [← h]
  ring

/-- Statement (5): a family vanishing at the identity has a finite chart expansion. -/
private theorem exists_expansion {f : ℂ → G F → ℂ} (hf : IsFamily χ f) (h1 : ∀ s, f s 1 = 0) :
    ∃ (n : ℕ) (φ : Fin n → SchwartzBruhat F) (a : Fin n → ℂ → ℂ),
      (∀ i, AnalyticOnNhd ℂ (a i) Set.univ) ∧ ∀ s b, f s (chart b) = ∑ i, a i s * φ i b := by
  classical
  obtain ⟨hs, ha, K, hK⟩ := hf
  let Φ : F → ℂ → ℂ := fun b s => f s (chart b)
  have hloc : IsLocallyConstant Φ :=
    chart_locallyConstant K (fun g s => f s g) fun k g => funext fun s => hK s k g
  obtain ⟨C, hC, hCv⟩ := exists_compact_inv_mem (lower_mem_nhds K)
  have hzero : ∀ b ∉ C, Φ b = 0 := by
    intro b hb
    funext s
    exact chart_vanish χ ((isSection_iff χ s _).mp (hs s)).1 K (hK s) (h1 s)
      (hCv b hb).1 (hCv b hb).2
  have hfin : (Set.range Φ).Finite := by
    have : CompactSpace C := isCompact_iff_compactSpace.mp hC
    have h2 := (hloc.comp_continuous continuous_subtype_val :
      IsLocallyConstant (Φ ∘ (Subtype.val : C → F))).range_finite
    apply (h2.insert 0).subset
    rintro _ ⟨b, rfl⟩
    by_cases hb : b ∈ C
    · exact Set.mem_insert_of_mem _ ⟨⟨b, hb⟩, rfl⟩
    · rw [hzero b hb]
      exact Set.mem_insert _ _
  let T : Finset (ℂ → ℂ) := hfin.toFinset.erase 0
  have hφ : ∀ w ∈ T, (fun b => if Φ b = w then (1 : ℂ) else 0) ∈ schwartzBruhatSubmodule F := by
    intro w hw
    have hw0 : w ≠ 0 := Finset.ne_of_mem_erase hw
    refine ⟨hloc.comp (fun x => if x = w then (1 : ℂ) else 0), HasCompactSupport.intro hC ?_⟩
    intro b hb
    rw [hzero b hb]
    simp only [ite_eq_right_iff]
    exact fun h => absurd h.symm hw0
  let e := T.equivFin
  refine ⟨T.card, fun i => ⟨fun b => if Φ b = (e.symm i).val then 1 else 0, hφ _ (e.symm i).2⟩,
    fun i => (e.symm i).val, fun i => ?_, fun s b => ?_⟩
  · obtain ⟨b, hb⟩ : (e.symm i).val ∈ Set.range Φ :=
      hfin.mem_toFinset.mp (Finset.mem_of_mem_erase (e.symm i).2)
    show AnalyticOnNhd ℂ (e.symm i).val Set.univ
    rw [← hb]
    exact ha (chart b)
  · change Φ b s = ∑ i : Fin T.card, (e.symm i).val s *
      (if Φ b = (e.symm i).val then (1 : ℂ) else 0)
    have hsum : ∑ i : Fin T.card, (e.symm i).val s *
        (if Φ b = (e.symm i).val then (1 : ℂ) else 0) =
        ∑ w ∈ T, w s * (if Φ b = w then (1 : ℂ) else 0) := by
      rw [← Finset.sum_coe_sort T]
      exact Equiv.sum_comp e.symm (fun x : T => x.val s * (if Φ b = x.val then (1 : ℂ) else 0))
    rw [hsum]
    simp only [mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq]
    split_ifs with h
    · rfl
    · have h0 : Φ b = 0 := by
        by_contra hne
        exact h (Finset.mem_erase.mpr ⟨hne, hfin.mem_toFinset.mpr ⟨b, rfl⟩⟩)
      rw [h0]
      rfl

/-- The elementary properties of holomorphic families of sections for `SL₂`. -/
theorem family (F : Type u) [Field F] [TopologicalSpace F] [ValuativeRel F]
    [IsNonarchimedeanLocalField F] (χ : Quasicharacter F) : FamilyStatement F χ :=
  ⟨fun _ _ hf h1 => exists_test_of_vanishing χ hf h1,
    fun φ => isFamily_test χ φ,
    fun _ _ hv => exists_family χ hv,
    fun _ hf h => isFamily_translate χ hf h,
    fun _ hf h1 => exists_expansion χ hf h1⟩

end Langlands.Endoscopy.SL2
