import Langlands.Correspondence.Laumon.SlopesProof
import Langlands.Correspondence.Laumon.WildImageFiniteProof
import Langlands.Galois.Local.WildInertiaCommutators
import Langlands.Correspondence.Laumon.SlopeCalculus
import Langlands.LinearAlgebra.SubmoduleFinrank
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# The Swan conductor `s(V)` as an integral over the upper ramification filtration

Laumon 1987, (2.1.2.5), p. 152, defines the Swan conductor of a continuous ℓ-adic
representation `V` of the Galois group of a local field as `s(V) = Σ_λ λ · dim V_λ`, the sum
over the slopes `λ` of `V`; the Library's `ladicSwan` is this sum. For `v > 0` the vectors fixed
by the upper ramification group `G^v` are the sum of the slope summands `V_λ` with `λ < v`, so
the codimension of `V^{G^v}` is `Σ_{λ ≥ v} dim V_λ` and

`s(V) = ∫_0^∞ codim V^{G^v} dv`.

The module proves both facts (`fixedVectors_upper_eq_iSup`,
`finrank_sub_finrank_fixedVectors_upper` and `ladicSwan_eq_integral`) from the properties of
the slope decomposition in `SlopesExactStatement`, proved by `slopesExact`. It also proves that
for `v > 0` the group `G^v` acts through finitely many operators, each of order a power of the
residue characteristic (`finite_image_upper` and `exists_pow_eq_one_of_mem_upper`, from
`wildImageFinite`).
-/

noncomputable section

universe uK uΩ uH uV

open ValuativeRel MeasureTheory Module
open Langlands.Ramification.Local (localAbsoluteUpperRamificationGroup localWildInertia
  localAbsoluteUpperRamificationGroup_le_localWildInertia
  localAbsoluteUpperRamificationGroup_antitone)
open Langlands.Henniart.LocalNumerical (IsLadicContinuous IsLadicDefinedOverFiniteExtension)
open Langlands.FiniteImageSplitting (mem_fixedVectors_iff fixedVectors_le_of_image_subset)

namespace Langlands.Henniart.Laumon

/-- For finitely many nonnegative reals `μ` with weights `d μ`,
`Σ_μ μ · d μ = ∫_0^∞ Σ_{μ ≥ v} d μ dv`. -/
theorem finsetSum_mul_eq_setIntegral (s : Finset ℝ) (d : ℝ → ℝ) (hs : ∀ μ ∈ s, 0 ≤ μ) :
    ∑ μ ∈ s, μ * d μ = ∫ v in Set.Ioi (0 : ℝ), ∑ μ ∈ s, if v ≤ μ then d μ else 0 := by
  have hcongr : Set.EqOn (fun v : ℝ ↦ ∑ μ ∈ s, if v ≤ μ then d μ else 0)
      (fun v ↦ ∑ μ ∈ s, (Set.Ioc 0 μ).indicator (fun _ ↦ d μ) v) (Set.Ioi 0) := by
    intro v hv
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    simp only [Set.indicator_apply, Set.mem_Ioc, Set.mem_Ioi.mp hv, true_and]
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_finsetSum]
  · refine Finset.sum_congr rfl fun μ hμ ↦ ?_
    rw [integral_indicator_const _ measurableSet_Ioc, measureReal_restrict_apply measurableSet_Ioc,
      Set.inter_eq_left.mpr Set.Ioc_subset_Ioi_self, Real.volume_real_Ioc_of_le (hs μ hμ),
      sub_zero, smul_eq_mul]
  · intro μ _
    refine (integrable_indicator_iff measurableSet_Ioc).2 (integrableOn_const ?_)
    rw [Measure.restrict_apply measurableSet_Ioc]
    exact (measure_mono Set.inter_subset_left).trans_lt measure_Ioc_lt_top |>.ne

variable {K : Type uK} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]
  {Ω : Type uΩ} [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]
  {H : Type uH} [Group H] {f : H →* (Ω ≃ₐ[K] Ω)} {ℓ : ℕ} [Fact ℓ.Prime]

/-- `G^v ⊆ G^{μ}` gives `V^{G^μ} ⊆ V^{G^v}` along `f`. -/
theorem fixedVectors_upper_mono (A : FiniteRepresentation.{0, uH, uV} (PadicAlgCl ℓ) H)
    {μ v : ℝ} (h : μ ≤ v) :
    fixedVectors A.representation ((localAbsoluteUpperRamificationGroup K Ω μ).comap f) ≤
      fixedVectors A.representation ((localAbsoluteUpperRamificationGroup K Ω v).comap f) :=
  fixedVectors_le_of_image_subset (Set.image_mono fun _ hx ↦
    localAbsoluteUpperRamificationGroup_antitone K Ω h hx)

/-- For `v > 0`, every slope summand `V_μ` with `μ < v` is fixed by `G^v`. -/
theorem slopeSummand_le_fixedVectors_upper
    (A : FiniteRepresentation.{0, uH, uV} (PadicAlgCl ℓ) H) {μ v : ℝ} (hv : 0 < v)
    (hμv : μ < v) :
    slopeSummand f A μ ≤
      fixedVectors A.representation ((localAbsoluteUpperRamificationGroup K Ω v).comap f) := by
  unfold slopeSummand
  split_ifs with h0 hpos
  · exact fixedVectors_le_of_image_subset (Set.image_mono fun _ hx ↦
      localAbsoluteUpperRamificationGroup_le_localWildInertia K Ω hv hx)
  · exact inf_le_left.trans (fixedVectors_le_of_image_subset (Set.image_mono fun _ hx ↦
      localAbsoluteUpperRamificationGroup_le_upperPlus K Ω hμv hx))
  · exact bot_le

variable [TopologicalSpace H]

/-- **The vectors fixed by `G^v` are the slope summands of slope `< v`.** Let `V` be a continuous
ℓ-adic representation with a finite model of a group `H` embedded in the Galois group of a local
field `K` with image containing wild inertia, `ℓ` invertible in the residue field. For `v > 0`,
the vectors fixed by the upper ramification group `G^v` form the sum of the slope summands
`V_μ`, `μ < v`. -/
theorem fixedVectors_upper_eq_iSup (hℓ : ((ℓ : ℕ) : 𝓀[K]) ≠ 0) (hf : Topology.IsEmbedding f)
    (hP : localWildInertia K Ω ≤ f.range)
    (A : FiniteRepresentation.{0, uH, uV} (PadicAlgCl ℓ) H) (hc : IsLadicContinuous ℓ A)
    (hd : IsLadicDefinedOverFiniteExtension ℓ A) {v : ℝ} (hv : 0 < v) :
    fixedVectors A.representation ((localAbsoluteUpperRamificationGroup K Ω v).comap f) =
      ⨆ (μ : ℝ) (_ : μ < v), slopeSummand f A μ := by
  obtain ⟨hfin, hint, hstab, hbot, -, -⟩ := (slopesExact K Ω ℓ hℓ H f hf hP).1 A hc hd
  refine le_antisymm ?_ (iSup₂_le fun μ hμ ↦ slopeSummand_le_fixedVectors_upper A hv hμ)
  intro x hx
  classical
  set T := hfin.toFinset
  have hT : ∀ μ, μ ∉ T → slopeSummand f A μ = ⊥ := fun μ hμ ↦ by
    simpa [T, mem_slopeSupport] using hμ
  have htop : (⨆ μ ∈ T, slopeSummand f A μ) = ⊤ := by
    rw [eq_top_iff, ← hint.submodule_iSup_eq_top]
    refine iSup_le fun μ ↦ ?_
    by_cases hμ : μ ∈ T
    · exact le_biSup (fun μ ↦ slopeSummand f A μ) hμ
    · rw [hT μ hμ]
      exact bot_le
  have hxT : x ∈ ⨆ μ ∈ T, slopeSummand f A μ := htop ▸ Submodule.mem_top
  obtain ⟨m, hm⟩ := (Submodule.mem_iSup_finset_iff_exists_sum _ x).mp hxT
  have hind := hint.submodule_iSupIndep
  -- each component of a fixed vector is fixed
  have hcomp : ∀ μ ∈ T, (m μ : A) ∈
      fixedVectors A.representation ((localAbsoluteUpperRamificationGroup K Ω v).comap f) := by
    intro μ hμ
    rw [mem_fixedVectors_iff]
    intro g hg
    have hsum : ∑ ν ∈ T, A.representation g (m ν : A) = ∑ ν ∈ T, (m ν : A) := by
      rw [← map_sum, hm]
      exact (mem_fixedVectors_iff.mp hx) g hg
    exact (iSupIndep_iff_finsetSum_eq_imp_eq _).mp hind T _ _
      (fun ν _ ↦ ⟨hstab ν g _ (m ν).2, (m ν).2⟩) hsum μ hμ
  -- components of slope `≥ v` vanish
  have hzero : ∀ μ ∈ T, v ≤ μ → (m μ : A) = 0 := by
    intro μ hμ hvμ
    have hmem : (m μ : A) ∈ slopeSummand f A μ ⊓
        fixedVectors A.representation ((localAbsoluteUpperRamificationGroup K Ω μ).comap f) :=
      ⟨(m μ).2, mem_fixedVectors_iff.mpr fun g hg ↦ (mem_fixedVectors_iff.mp (hcomp μ hμ)) g
        (localAbsoluteUpperRamificationGroup_antitone K Ω hvμ hg)⟩
    rw [hbot μ (hv.trans_le hvμ)] at hmem
    exact (Submodule.mem_bot _).mp hmem
  rw [← hm]
  refine Submodule.sum_mem _ fun μ hμ ↦ ?_
  by_cases hμv : μ < v
  · exact (le_iSup₂_of_le μ hμv le_rfl : slopeSummand f A μ ≤ _) (m μ).2
  · rw [hzero μ hμ (not_lt.mp hμv)]
    exact Submodule.zero_mem _

/-- **Codimension of the fixed vectors of `G^v`.** Under the hypotheses of
`fixedVectors_upper_eq_iSup`, for `v > 0`, `dim V - dim V^{G^v} = Σ_{μ ≥ v} dim V_μ`, the sum
over the (finitely many) slopes `μ ≥ v`. -/
theorem finrank_sub_finrank_fixedVectors_upper (hℓ : ((ℓ : ℕ) : 𝓀[K]) ≠ 0)
    (hf : Topology.IsEmbedding f) (hP : localWildInertia K Ω ≤ f.range)
    (A : FiniteRepresentation.{0, uH, uV} (PadicAlgCl ℓ) H) (hc : IsLadicContinuous ℓ A)
    (hd : IsLadicDefinedOverFiniteExtension ℓ A) (hfin : (slopeSupport f A).Finite) {v : ℝ}
    (hv : 0 < v) :
    (finrank (PadicAlgCl ℓ) A : ℝ) - finrank (PadicAlgCl ℓ)
        (fixedVectors A.representation ((localAbsoluteUpperRamificationGroup K Ω v).comap f)) =
      ∑ μ ∈ hfin.toFinset, if v ≤ μ then (finrank (PadicAlgCl ℓ) (slopeSummand f A μ) : ℝ)
        else 0 := by
  classical
  obtain ⟨-, hint, -, -, -, -⟩ := (slopesExact K Ω ℓ hℓ H f hf hP).1 A hc hd
  set T := hfin.toFinset
  have hT : ∀ μ, μ ∉ T → slopeSummand f A μ = ⊥ := fun μ hμ ↦ by
    simpa [T, mem_slopeSupport] using hμ
  have hind := hint.submodule_iSupIndep
  have htop : (⨆ μ ∈ T, slopeSummand f A μ) = ⊤ := by
    rw [eq_top_iff, ← hint.submodule_iSup_eq_top]
    refine iSup_le fun μ ↦ ?_
    by_cases hμ : μ ∈ T
    · exact le_biSup (fun μ ↦ slopeSummand f A μ) hμ
    · rw [hT μ hμ]
      exact bot_le
  have hfix : fixedVectors A.representation
      ((localAbsoluteUpperRamificationGroup K Ω v).comap f) =
        ⨆ μ ∈ T.filter (· < v), slopeSummand f A μ := by
    rw [fixedVectors_upper_eq_iSup hℓ hf hP A hc hd hv]
    refine le_antisymm (iSup₂_le fun μ hμ ↦ ?_) (iSup₂_le fun μ hμ ↦ ?_)
    · by_cases hμT : μ ∈ T
      · exact le_biSup (fun μ ↦ slopeSummand f A μ) (Finset.mem_filter.mpr ⟨hμT, hμ⟩)
      · rw [hT μ hμT]
        exact bot_le
    · exact le_iSup₂_of_le μ (Finset.mem_filter.mp hμ).2 le_rfl
  have hdim : finrank (PadicAlgCl ℓ) A = ∑ μ ∈ T, finrank (PadicAlgCl ℓ) (slopeSummand f A μ) := by
    rw [← Langlands.Plancherel.finrank_biSup_eq_sum hind T, htop, finrank_top]
  rw [hfix, Langlands.Plancherel.finrank_biSup_eq_sum hind, hdim, Nat.cast_sum, Nat.cast_sum,
    ← Finset.sum_filter_add_sum_filter_not T (· < v), add_sub_cancel_left, Finset.sum_filter]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  simp only [not_lt]

/-- **The Swan conductor as an integral** (Laumon 1987, (2.1.2.5), p. 152, with the slope
description of `V^{G^v}`). Under the hypotheses of `fixedVectors_upper_eq_iSup`,
`s(V) = ∫_0^∞ (dim V - dim V^{G^v}) dv`. -/
theorem ladicSwan_eq_integral (hℓ : ((ℓ : ℕ) : 𝓀[K]) ≠ 0) (hf : Topology.IsEmbedding f)
    (hP : localWildInertia K Ω ≤ f.range)
    (A : FiniteRepresentation.{0, uH, uV} (PadicAlgCl ℓ) H) (hc : IsLadicContinuous ℓ A)
    (hd : IsLadicDefinedOverFiniteExtension ℓ A) :
    ladicSwan f A = ∫ v in Set.Ioi (0 : ℝ), ((finrank (PadicAlgCl ℓ) A : ℝ) -
      finrank (PadicAlgCl ℓ)
        (fixedVectors A.representation ((localAbsoluteUpperRamificationGroup K Ω v).comap f))) := by
  classical
  obtain ⟨hfin, -, -, -, -, -⟩ := (slopesExact K Ω ℓ hℓ H f hf hP).1 A hc hd
  set T := hfin.toFinset
  have hnonneg : ∀ μ ∈ T, 0 ≤ μ := by
    intro μ hμ
    by_contra hneg
    have : slopeSummand f A μ = ⊥ := by
      rw [slopeSummand, ite_eq_right (by intro h; exact hneg h.ge),
        ite_eq_right (by intro h; exact hneg h.le)]
    exact (Set.Finite.mem_toFinset hfin).mp hμ this
  have hsupp : Function.support (fun μ : ℝ ↦ μ *
      (finrank (PadicAlgCl ℓ) (slopeSummand f A μ) : ℝ)) ⊆ T := by
    intro μ hμ
    rw [Set.Finite.coe_toFinset]
    intro hbot
    apply hμ
    simp [hbot]
  rw [ladicSwan, finsum_eq_sum_of_support_subset _ hsupp,
    finsetSum_mul_eq_setIntegral T _ hnonneg]
  exact setIntegral_congr_fun measurableSet_Ioi fun v hv ↦
    (finrank_sub_finrank_fixedVectors_upper hℓ hf hP A hc hd hfin hv).symm

/-- **`G^v` acts with finite image.** Under the hypotheses of `fixedVectors_upper_eq_iSup`, for
`v > 0` the elements of `H` mapping into `G^v` act on `V` through finitely many operators: they
lie in wild inertia, which acts with finite image (`wildImageFinite`). -/
theorem finite_image_upper (hℓ : ((ℓ : ℕ) : 𝓀[K]) ≠ 0) (hf : Topology.IsEmbedding f)
    (hP : localWildInertia K Ω ≤ f.range)
    (A : FiniteRepresentation.{0, uH, uV} (PadicAlgCl ℓ) H) (hc : IsLadicContinuous ℓ A)
    (hd : IsLadicDefinedOverFiniteExtension ℓ A) {v : ℝ} (hv : 0 < v) :
    (A.representation '' ((localAbsoluteUpperRamificationGroup K Ω v).comap f : Set H)).Finite :=
  (wildImageFinite K Ω ℓ hℓ H f hf hP A hc hd).2.1.subset
    (Set.image_mono fun _ hh ↦ localAbsoluteUpperRamificationGroup_le_localWildInertia K Ω hv hh)

/-- **`G^v` acts through a `p`-group.** Under the hypotheses of `fixedVectors_upper_eq_iSup`,
for `v > 0` every element `h` of `H` mapping into `G^v` acts on `V` by an operator of order a
power of the residue characteristic `p`. The action of wild inertia factors through a finite
Galois subextension `L` (`wildImageFinite`), and some `p`-power of `f h` acts trivially on `L`
(`Langlands.Ramification.Local.exists_pow_mem_of_mem_localWildInertia`). -/
theorem exists_pow_eq_one_of_mem_upper (hℓ : ((ℓ : ℕ) : 𝓀[K]) ≠ 0)
    (hf : Topology.IsEmbedding f) (hP : localWildInertia K Ω ≤ f.range)
    (A : FiniteRepresentation.{0, uH, uV} (PadicAlgCl ℓ) H) (hc : IsLadicContinuous ℓ A)
    (hd : IsLadicDefinedOverFiniteExtension ℓ A) {v : ℝ} (hv : 0 < v) {h : H}
    (hh : f h ∈ localAbsoluteUpperRamificationGroup K Ω v) :
    ∃ a : ℕ, A.representation h ^ ringChar 𝓀[K] ^ a = 1 := by
  obtain ⟨⟨L, hL⟩, -, -⟩ := wildImageFinite K Ω ℓ hℓ H f hf hP A hc hd
  have hw : f h ∈ localWildInertia K Ω :=
    localAbsoluteUpperRamificationGroup_le_localWildInertia K Ω hv hh
  have hU : (L.toIntermediateField.fixingSubgroup : Set (Ω ≃ₐ[K] Ω)) ∈ nhds 1 :=
    (IntermediateField.fixingSubgroup_isOpen L.toIntermediateField).mem_nhds
      (Subgroup.one_mem _)
  obtain ⟨a, ha⟩ := Ramification.Local.exists_pow_mem_of_mem_localWildInertia K Ω hw hU
  refine ⟨a, ?_⟩
  rw [← map_pow]
  refine hL _ (by rw [map_pow]; exact Subgroup.pow_mem _ hw _) ?_
  have hk : f h ^ ringChar 𝓀[K] ^ a ∈
      (AlgEquiv.restrictNormalHom L.toIntermediateField).ker := by
    rw [IntermediateField.restrictNormalHom_ker]
    exact ha
  rw [map_pow]
  exact hk

end Langlands.Henniart.Laumon
