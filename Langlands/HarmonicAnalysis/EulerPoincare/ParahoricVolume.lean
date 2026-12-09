import Langlands.HarmonicAnalysis.EulerPoincare.ParahoricReduction
import Langlands.Algebra.DivisionStableLatticeChains
import Langlands.Algebra.LocalDivisionReducedDegree
import Langlands.Combinatorics.CyclicGapBlocks
import Langlands.Combinatorics.CyclicGapIdentityProof
import Langlands.Combinatorics.FlagLinearIndependentCount

/-! # Volumes of the parahoric subgroups of `GL_m(D)`

Let `B ≅ M_m(D)` be a central simple algebra over a nonarchimedean local field `K`, with `D` a
central division algebra whose residue field has `Q` elements. For a nonempty `t ⊆ {0, …, m-1}`
let `P_t ⊆ GL_m(D)` be the parahoric subgroup stabilizing the lattices `Λ_s` (`s ∈ t`). This module
computes the volume of `P_t` for the Haar measure on `Bˣ` attached to the reduced-trace self-dual
measure `μ_B` of an additive character:

  `vol(P_t) = μ_B(e⁻¹ M_m(𝔭_D)) · Q^{m(m-1)/2} · ∏_{s ∈ t} ∏_{k=1}^{gap_t(s)} (Q^k - 1)`,

and deduces from the cyclic gap identity the alternating sum
`∑_t (-1)^{|t|-1} / vol(P_t) = (-1)^{m-1} / (μ_B(e⁻¹ M_m(𝔭_D)) Q^{m(m-1)/2} (Q^m - 1))`.
It also records that `Q = q^d` for `q` the order of the residue field of `K` and `d` the reduced
degree of `D`, and combines the sum with the volume of `e⁻¹ M_m(𝒪_D)` into
`(1/n) ∑_t (-1)^{|t|-1} / vol(P_t) = (-1)^{m-1} q^{n(n+1)/2} √(q^{-c n²}) / (n (q^n - 1))`, where
`n = m d` and `c` is the conductor exponent of the additive character.
-/

noncomputable section

open MeasureTheory Matrix Langlands.CentralDivision Langlands.Combinatorics
open Langlands.HarmonicAnalysis.UnitConjugation
open scoped ENNReal NNReal Pointwise
open ValuativeRel

namespace Langlands.HarmonicAnalysis.EulerPoincare

universe u

variable {K D : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [DivisionRing D] [Algebra K D]
  [FiniteDimensional K D] [Algebra.IsCentral K D] {m : ℕ}

/-! ### The order of the residue field and the reduction of `P_t` -/

variable (K D) in
/-- The residue field of `D` has `q^d` elements, where `q` is the order of the residue field of
`K` and `d` the reduced degree of `D`. -/
theorem natCard_residue :
    Nat.card (residue K D) = Nat.card 𝓀[K] ^ CentralSimple.reducedDegree K D := by
  let := localDivisionResidueField K D
  let := localDivisionResidueAlgebra K D
  have := localDivisionResidue_finiteDimensional K D
  rw [Module.natCard_eq_pow_finrank (K := 𝓀[K]), localDivisionResidue_finrank_eq_reducedDegree]

theorem one_le_natCard_residue : 1 ≤ Nat.card (residue K D) :=
  Nat.one_le_iff_ne_zero.mpr (Nat.card_pos (α := residue K D)).ne'

theorem one_lt_natCard_residue : 1 < Nat.card (residue K D) :=
  Finite.one_lt_card_iff_nontrivial.mpr inferInstance

/-- The zero pattern of `residuePattern` for a finite set `t ⊆ ℕ` containing `0`, as a column
support condition: column `b` is supported in the rows `a < m - blockStart m t b`. -/
theorem residuePattern_image_natCast {t : Finset ℕ} (h0 : 0 ∈ t) :
    residuePattern K D m (t.image (Nat.cast : ℕ → ℤ)) =
      {M | IsUnit M ∧ ∀ a b : Fin m, m - blockStart m t b ≤ (a : ℕ) → M a b = 0} := by
  ext M
  simp only [residuePattern, Set.mem_ofPred_eq, Finset.forall_mem_image]
  refine and_congr_right fun _ => ⟨fun hM a b hab => ?_, fun hM s hs a b hbs has => ?_⟩
  · obtain ⟨s, hs, hbs, has⟩ := (exists_mem_iff_sub_blockStart_le h0 b.isLt).mpr hab
    exact hM hs a b (by omega) (by omega)
  · exact hM a b ((exists_mem_iff_sub_blockStart_le h0 b.isLt).mp ⟨s, hs, by omega, by omega⟩)

/-- **The order of the reduction of `P_t`.** For `0 ∈ t ⊆ {0, …, m-1}`, the number of invertible
residue matrices with the zero pattern of `P_t` is `Q^{m(m-1)/2} ∏_{s ∈ t} [gap_t(s)]`, where
`[g] = ∏_{k=1}^{g} (Q^k - 1)`. -/
theorem ncard_residuePattern_image_natCast {t : Finset ℕ} (h0 : 0 ∈ t)
    (ht : t ⊆ Finset.range m) :
    ((residuePattern K D m (t.image (Nat.cast : ℕ → ℤ))).ncard : ℝ) =
      (Nat.card (residue K D) : ℝ) ^ (m * (m - 1) / 2) *
        ∏ s ∈ t, unnormalizedQFactorial (Nat.card (residue K D)) (cyclicGap m t s) := by
  let := localDivisionResidueField K D
  have hmono : Monotone fun b : ℕ => m - blockStart m t b :=
    fun b b' hbb' => Nat.sub_le_sub_left (blockStart_antitone hbb') m
  have hcard : Nat.card ↥{M : Matrix (Fin m) (Fin m) (residue K D) |
      IsUnit M ∧ ∀ a b : Fin m, m - blockStart m t b ≤ (a : ℕ) → M a b = 0} =
      ∏ b : Fin m, (Nat.card (residue K D) ^ (m - blockStart m t b) -
        Nat.card (residue K D) ^ (b : ℕ)) :=
    natCard_isUnit_matrix_of_column_support (fun b => m - blockStart m t b) hmono
      (fun b => Nat.sub_le _ _)
  rw [residuePattern_image_natCast h0, ← Nat.card_coe_set_eq, hcard, Nat.cast_prod,
    Fin.prod_univ_eq_prod_range (fun b => ((Nat.card (residue K D) ^ (m - blockStart m t b) -
      Nat.card (residue K D) ^ b : ℕ) : ℝ)) m, ← prod_pow_sub_blockStart h0 ht]
  refine Finset.prod_congr rfl fun b hb => ?_
  have hlt := blockStart_add_lt h0 (Finset.mem_range.mp hb)
  rw [Nat.cast_sub (Nat.pow_le_pow_right one_le_natCard_residue (by omega)), Nat.cast_pow,
    Nat.cast_pow]

/-! ### Units of a compact open subgroup have trivial additive modulus -/

section Modulus

variable {B : Type u} [Ring B] [Algebra K B] [FiniteDimensional K B]
  [TopologicalSpace B] [IsModuleTopology K B] [IsTopologicalRing B] [LocallyCompactSpace B]

variable (K) in
include K in
/-- If a subgroup `H` of `Bˣ` is open and its image in `B` lies in a compact set, then
multiplication by every element of `H` preserves the additive Haar measure of `B`. -/
theorem distribHaarChar_eq_one_of_mem {H : Subgroup Bˣ} (hHo : IsOpen (H : Set Bˣ))
    {C : Set B} (hC : IsCompact C) (hHC : Units.val '' (H : Set Bˣ) ⊆ C) {g : Bˣ}
    (hg : g ∈ H) : distribHaarChar B g = 1 := by
  borelize B
  let μ : Measure B := Measure.addHaar
  set S : Set B := Units.val '' (H : Set Bˣ) with hS
  have hSo : IsOpen S :=
    (BaseChange.finiteAlgebra_isOpenEmbedding_unitsVal (F := K) (A := B)).isOpenMap _ hHo
  have hSne : S.Nonempty := ⟨1, 1, H.one_mem, Units.val_one⟩
  have hgS : g • S = S := by
    ext x
    constructor
    · rintro ⟨_, ⟨h, hh, rfl⟩, rfl⟩
      exact ⟨g * h, H.mul_mem hg hh, by simp⟩
    · rintro ⟨h, hh, rfl⟩
      refine ⟨_, ⟨g⁻¹ * h, H.mul_mem (H.inv_mem hg) hh, rfl⟩, ?_⟩
      simp
  apply distribHaarChar_eq_of_measure_smul_eq_mul (μ := μ) (s := S)
    (hSo.measure_ne_zero μ hSne) ((measure_mono hHC).trans_lt hC.measure_lt_top).ne
  rw [hgS, ENNReal.coe_one, one_mul]

end Modulus

/-! ### The volume of `P_t` -/

/-- For `0 ∈ t ⊆ {0, …, m-1}`, the image in `B` of the units mapped into `P_t` is the set of
`x ∈ e⁻¹ M_m(𝒪_D)` whose reduction lies in `residuePattern t`. -/
theorem image_val_preimage_parahoricUnits {B : Type u} [Ring B] [Algebra K B]
    (e : B ≃ₐ[K] Matrix (Fin m) (Fin m) D)
    (φ : Bˣ ≃* (Matrix (Fin m) (Fin m) D)ˣ)
    (hφe : ∀ g : Bˣ, (φ g : Matrix (Fin m) (Fin m) D) = e g) {t : Finset ℤ}
    (ht : ∀ s ∈ t, 0 ≤ s ∧ s < m) (h0 : 0 ∈ t) :
    Units.val '' (φ ⁻¹' (parahoricUnits K D m t : Set _)) =
      (algLattice K D e 0 : Set B) ∩
        (fun x => matResidue K D m 0 (e x)) ⁻¹' residuePattern K D m t := by
  ext x
  constructor
  · rintro ⟨g, hg, rfl⟩
    exact (exists_mem_parahoricUnits_iff ht h0 (e g)).mp ⟨φ g, hg, hφe g⟩
  · rintro ⟨hx0, hxR⟩
    obtain ⟨g', hg', hg'x⟩ := (exists_mem_parahoricUnits_iff ht h0 (e x)).mpr ⟨hx0, hxR⟩
    refine ⟨φ.symm g', by simpa using hg', e.injective ?_⟩
    rw [← hφe, MulEquiv.apply_symm_apply, hg'x]

section Volume

variable [TopologicalSpace D] [IsModuleTopology K D]
  {B : Type u} [Ring B] [Algebra K B] [FiniteDimensional K B] [Algebra.IsCentral K B]
  [IsSimpleRing B] [TopologicalSpace B] [IsModuleTopology K B] [IsTopologicalRing B]
  [LocallyCompactSpace B] [T2Space B] [MeasurableSpace B] [BorelSpace B]
  [MeasurableSpace Bˣ] [BorelSpace Bˣ]

/-- **The volume of `P_t` for `0 ∈ t`.** For `0 ∈ t ⊆ {0, …, m-1}`, the units of `B` mapped into
`P_t` have volume `#residuePattern(t) · μ_B(e⁻¹ M_m(𝔭_D))`. -/
theorem reducedTraceUnitHaar_preimage_parahoricUnits_of_zero_mem
    (ψ : UnitaryAdditiveCharacter K) (e : B ≃ₐ[K] Matrix (Fin m) (Fin m) D)
    (φ : Bˣ ≃* (Matrix (Fin m) (Fin m) D)ˣ) (hφ : Continuous φ)
    (hφe : ∀ g : Bˣ, (φ g : Matrix (Fin m) (Fin m) D) = e g) {t : Finset ℤ}
    (ht : ∀ s ∈ t, 0 ≤ s ∧ s < m) (h0 : 0 ∈ t) :
    reducedTraceUnitHaar K B ψ (φ ⁻¹' (parahoricUnits K D m t : Set _)) =
      (residuePattern K D m t).ncard *
        reducedTraceSelfDualMeasure K B ψ (algLattice K D e 1) := by
  set H : Subgroup Bˣ := (parahoricUnits K D m t).comap φ.toMonoidHom
  have hHset : (H : Set Bˣ) = φ ⁻¹' (parahoricUnits K D m t : Set _) := rfl
  have hHo : IsOpen (H : Set Bˣ) := (isOpen_parahoricUnits t).preimage hφ
  have hval := BaseChange.finiteAlgebra_isOpenEmbedding_unitsVal (F := K) (A := B)
  have himage := image_val_preimage_parahoricUnits e φ hφe ht h0
  have hchar : Set.EqOn (fun g : Bˣ => ((distribHaarChar B g : ℝ≥0) : ℝ≥0∞)⁻¹) 1
      (H : Set Bˣ) := by
    intro g hg
    change ((distribHaarChar B g : ℝ≥0) : ℝ≥0∞)⁻¹ = 1
    rw [distribHaarChar_eq_one_of_mem K hHo (isCompact_algLattice e 0) ?_ hg, ENNReal.coe_one,
      inv_one]
    rw [hHset, himage]
    exact Set.inter_subset_left
  have := reducedTraceSelfDualMeasure_isAddHaarMeasure K B ψ
  have hcount := measure_algLattice_inter_preimage (reducedTraceSelfDualMeasure K B ψ) e 0
    (by rw [zero_add]; exact (isOpen_algLattice e 1).measurableSet) (residuePattern K D m t)
  rw [zero_add] at hcount
  rw [reducedTraceUnitHaar_eq, ← hHset, withDensity_apply _ hHo.measurableSet,
    setLIntegral_congr_fun hHo.measurableSet hchar]
  simp only [Pi.one_apply]
  rw [setLIntegral_one, hval.measurableEmbedding.comap_apply, hHset, himage, hcount]

/-- **The volume of `P_t`.** For a nonempty `t ⊆ {0, …, m-1}`, the units of `B` mapped into
`P_t` have volume `μ_B(e⁻¹ M_m(𝔭_D)) · Q^{m(m-1)/2} · ∏_{s ∈ t} [gap_t(s)]`, where `Q` is the order
of the residue field of `D` and `[g] = ∏_{k=1}^{g} (Q^k - 1)`. -/
theorem measureReal_preimage_parahoricUnits (ψ : UnitaryAdditiveCharacter K)
    (e : B ≃ₐ[K] Matrix (Fin m) (Fin m) D) (φ : Bˣ ≃* (Matrix (Fin m) (Fin m) D)ˣ)
    (hφ : Continuous φ) (hφe : ∀ g : Bˣ, (φ g : Matrix (Fin m) (Fin m) D) = e g)
    {t : Finset ℕ} (htne : t.Nonempty) (ht : t ⊆ Finset.range m) :
    (reducedTraceUnitHaar K B ψ).real
        (φ ⁻¹' (parahoricUnits K D m (t.image (Nat.cast : ℕ → ℤ)) : Set _)) =
      (reducedTraceSelfDualMeasure K B ψ).real (algLattice K D e 1) *
        ((Nat.card (residue K D) : ℝ) ^ (m * (m - 1) / 2) *
          ∏ s ∈ t, unnormalizedQFactorial (Nat.card (residue K D)) (cyclicGap m t s)) := by
  have := reducedTraceUnitHaar_isHaarMeasure K B ψ
  have := reducedTraceUnitHaar_isMulRightInvariant K B ψ
  set t₀ := t.min' htne
  set t' := t.image (· - t₀) with ht'def
  clear_value t'
  have hle : ∀ s ∈ t, t₀ ≤ s := fun s hs => t.min'_le s hs
  have h0 : 0 ∈ t' := by
    rw [ht'def]
    exact Finset.mem_image.mpr ⟨t₀, t.min'_mem htne, Nat.sub_self _⟩
  have ht'm : ∀ s ∈ t', s + t₀ < m := by
    intro s hs
    rw [ht'def] at hs
    obtain ⟨s', hs', rfl⟩ := Finset.mem_image.mp hs
    have := hle s' hs'
    have := Finset.mem_range.mp (ht hs')
    omega
  have ht' : t' ⊆ Finset.range m :=
    fun s hs => Finset.mem_range.mpr (by have := ht'm s hs; omega)
  have htt' : t'.image (· + t₀) = t := by
    ext s
    simp only [ht'def, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      rwa [Nat.sub_add_cancel (hle x hx)]
    · intro hs
      exact ⟨s - t₀, ⟨s, hs, rfl⟩, Nat.sub_add_cancel (hle s hs)⟩
  have hT : t.image (Nat.cast : ℕ → ℤ) =
      (t'.image (Nat.cast : ℕ → ℤ)).image (· + (t₀ : ℤ)) := by
    conv_lhs => rw [← htt']
    rw [Finset.image_image, Finset.image_image]
    refine Finset.image_congr fun s _ => ?_
    simp only [Function.comp_apply, Nat.cast_add]
  have hT' : ∀ s ∈ t'.image (Nat.cast : ℕ → ℤ), 0 ≤ s ∧ s < m := by
    intro s hs
    obtain ⟨s', hs', rfl⟩ := Finset.mem_image.mp hs
    have := Finset.mem_range.mp (ht' hs')
    omega
  have hT0 : (0 : ℤ) ∈ t'.image (Nat.cast : ℕ → ℤ) := Finset.mem_image.mpr ⟨0, h0, rfl⟩
  set c : Bˣ := φ.symm (shift K D m ^ (t₀ : ℤ))
  have hpre : φ ⁻¹' (parahoricUnits K D m (t.image (Nat.cast : ℕ → ℤ)) : Set _) =
      (fun g => c⁻¹ * g) ⁻¹' ((fun g => g * c) ⁻¹'
        (φ ⁻¹' (parahoricUnits K D m (t'.image (Nat.cast : ℕ → ℤ)) : Set _))) := by
    ext g
    simp only [Set.mem_preimage, SetLike.mem_coe, hT, mem_parahoricUnits_image_add, map_mul,
      map_inv, c, MulEquiv.apply_symm_apply, _root_.zpow_neg]
  have hgap : ∏ s ∈ t', unnormalizedQFactorial (Nat.card (residue K D)) (cyclicGap m t' s) =
      ∏ s ∈ t, unnormalizedQFactorial (Nat.card (residue K D)) (cyclicGap m t s) := by
    rw [← htt', Finset.prod_image (fun a _ b _ h => by simpa using h)]
    exact Finset.prod_congr rfl fun s hs => by
      rw [CyclicGapIdentity.cyclicGap_image_add t₀ ht'm hs]
  rw [measureReal_def, hpre, measure_preimage_mul, measure_preimage_mul_right,
    reducedTraceUnitHaar_preimage_parahoricUnits_of_zero_mem ψ e φ hφ hφe hT' hT0,
    ENNReal.toReal_mul, ENNReal.toReal_natCast, ncard_residuePattern_image_natCast h0 ht', hgap,
    measureReal_def]
  ring

omit [TopologicalSpace D] [IsModuleTopology K D] [FiniteDimensional K D] [Algebra.IsCentral K D]
  [TopologicalSpace B] [IsModuleTopology K B] [IsTopologicalRing B] [LocallyCompactSpace B]
  [T2Space B] [MeasurableSpace B] [BorelSpace B] [MeasurableSpace Bˣ] [BorelSpace Bˣ] in
/-- The nonempty subsets of `{0, …, m-1}` in `ℤ` are the images of those in `ℕ`. -/
theorem cyclicTypes_eq_image :
    cyclicTypes m = ((Finset.range m).powerset.filter Finset.Nonempty).image
      (Finset.image (Nat.cast : ℕ → ℤ)) := by
  ext T
  simp only [cyclicTypes, Finset.mem_filter, Finset.mem_powerset, Finset.mem_image]
  constructor
  · rintro ⟨hT, hne⟩
    refine ⟨T.image Int.toNat, ⟨fun s hs => ?_, hne.image _⟩, ?_⟩
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hs
      have := Finset.mem_Ico.mp (hT hx)
      exact Finset.mem_range.mpr (by omega)
    · rw [Finset.image_image]
      conv_rhs => rw [← Finset.image_id (s := T)]
      refine Finset.image_congr fun x hx => ?_
      have := Finset.mem_Ico.mp (hT hx)
      simp only [Function.comp_apply, id_eq]
      omega
  · rintro ⟨t, ⟨ht, hne⟩, rfl⟩
    refine ⟨fun x hx => ?_, hne.image _⟩
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hx
    have := Finset.mem_range.mp (ht hs)
    exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩

/-- **The alternating sum of inverse volumes.** For `m > 0`,
`∑_t (-1)^{|t|-1} / vol(P_t) = (-1)^{m-1} / (μ_B(e⁻¹ M_m(𝔭_D)) Q^{m(m-1)/2} (Q^m - 1))`, the sum
running over the nonempty `t ⊆ {0, …, m-1}`. -/
theorem sum_cyclicTypes_div_measureReal (ψ : UnitaryAdditiveCharacter K)
    (e : B ≃ₐ[K] Matrix (Fin m) (Fin m) D) (φ : Bˣ ≃* (Matrix (Fin m) (Fin m) D)ˣ)
    (hφ : Continuous φ) (hφe : ∀ g : Bˣ, (φ g : Matrix (Fin m) (Fin m) D) = e g) (hm : 0 < m) :
    ∑ T ∈ cyclicTypes m, (-1 : ℝ) ^ (T.card - 1) /
        (reducedTraceUnitHaar K B ψ).real (φ ⁻¹' (parahoricUnits K D m T : Set _)) =
      (-1 : ℝ) ^ (m - 1) / ((reducedTraceSelfDualMeasure K B ψ).real (algLattice K D e 1) *
        (Nat.card (residue K D) : ℝ) ^ (m * (m - 1) / 2) *
          ((Nat.card (residue K D) : ℝ) ^ m - 1)) := by
  have hQ : (1 : ℝ) < Nat.card (residue K D) := by exact_mod_cast one_lt_natCard_residue
  rw [cyclicTypes_eq_image, Finset.sum_image
    (fun t₁ _ t₂ _ h => Finset.image_injective Nat.cast_injective h)]
  have hterm : ∀ t ∈ (Finset.range m).powerset.filter Finset.Nonempty,
      (-1 : ℝ) ^ ((t.image (Nat.cast : ℕ → ℤ)).card - 1) /
        (reducedTraceUnitHaar K B ψ).real
          (φ ⁻¹' (parahoricUnits K D m (t.image (Nat.cast : ℕ → ℤ)) : Set _)) =
      (-1 : ℝ) ^ (t.card - 1) * (∏ s ∈ t,
          (unnormalizedQFactorial (Nat.card (residue K D)) (cyclicGap m t s))⁻¹) /
        ((reducedTraceSelfDualMeasure K B ψ).real (algLattice K D e 1) *
          (Nat.card (residue K D) : ℝ) ^ (m * (m - 1) / 2)) := by
    intro t ht
    rw [Finset.mem_filter, Finset.mem_powerset] at ht
    rw [measureReal_preimage_parahoricUnits ψ e φ hφ hφe ht.2 ht.1,
      Finset.card_image_of_injective _ Nat.cast_injective, Finset.prod_inv_distrib]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, cyclicGapIdentity m hm _ hQ, div_div,
    mul_comm ((Nat.card (residue K D) : ℝ) ^ m - 1)]

/-! ### The value at zero -/

/-- The constant `q^{n(n+1)/2} · √(q^{-c n²}) / (n (q^n - 1))`. For `q` the order of the residue
field of `K`, `c` the conductor exponent of the additive character and `n` the reduced degree of
`B`, it is `(-1)^{m-1}` times the value at `0` of the Euler–Poincaré function on `B ≅ M_m(D)`. -/
def eulerPoincareConstant (q : ℕ) (c : ℤ) (n : ℕ) : ℝ :=
  (q : ℝ) ^ (n * (n + 1) / 2) * √((q : ℝ) ^ (-(c * (n : ℤ) ^ 2))) / (n * ((q : ℝ) ^ n - 1))

theorem eulerPoincareConstant_ne_zero {q : ℕ} (hq : 1 < q) (c : ℤ) {n : ℕ} (hn : 0 < n) :
    eulerPoincareConstant q c n ≠ 0 := by
  have hq' : (1 : ℝ) < q := by exact_mod_cast hq
  have hqn : (1 : ℝ) < (q : ℝ) ^ n := one_lt_pow₀ hq' hn.ne'
  unfold eulerPoincareConstant
  refine div_ne_zero (mul_ne_zero (pow_ne_zero _ (by positivity)) ?_)
    (mul_ne_zero (by exact_mod_cast hn.ne') (by linarith))
  exact (Real.sqrt_pos.mpr (zpow_pos (by positivity) _)).ne'

theorem eulerPoincareConstant_zero (q n : ℕ) :
    eulerPoincareConstant q 0 n = (q : ℝ) ^ (n * (n + 1) / 2) / (n * ((q : ℝ) ^ n - 1)) := by
  simp [eulerPoincareConstant]

/-- The exponent bookkeeping behind the value at zero: if `x > 0`, `m > 0`, `V ≥ 0` and
`V² = (x^d)^{m² (c d + 1 - d)}`, then `V · (x^d)^{m(m-1)/2} · x^{n(n+1)/2} · √(x^{-c n²}) = (x^d)^{m²}`
for `n = m d`. -/
theorem mul_pow_mul_sqrt_eq {x : ℝ} (hx : 0 < x) {d m : ℕ} (hm : 0 < m) (c : ℤ) {V : ℝ}
    (hV : 0 ≤ V) (hsq : V ^ 2 = (x ^ d) ^ ((m * m : ℤ) * (c * d + 1 - d))) :
    V * (x ^ d) ^ (m * (m - 1) / 2) * (x ^ (m * d * (m * d + 1) / 2) *
      √(x ^ (-(c * ((m * d : ℕ) : ℤ) ^ 2)))) = (x ^ d) ^ (m * m) := by
  have hsqrt := Real.sq_sqrt (zpow_pos hx (-(c * ((m * d : ℕ) : ℤ) ^ 2))).le
  refine (pow_left_inj₀ (by positivity) (by positivity) two_ne_zero).mp ?_
  have ha : m * (m - 1) / 2 * 2 = m * (m - 1) :=
    Nat.div_mul_cancel (Nat.even_mul_pred_self m).two_dvd
  have hb : m * d * (m * d + 1) / 2 * 2 = m * d * (m * d + 1) :=
    Nat.div_mul_cancel (Nat.even_mul_succ_self (m * d)).two_dvd
  rw [mul_pow, mul_pow, mul_pow, hsqrt, hsq, ← pow_mul (x ^ d) (m * (m - 1) / 2) 2, ha,
    ← pow_mul x (m * d * (m * d + 1) / 2) 2, hb, ← pow_mul (x ^ d) (m * m) 2]
  simp only [← zpow_natCast, ← _root_.zpow_mul, ← zpow_add₀ hx.ne']
  congr 1
  push_cast [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hm.ne')]
  ring

/-- **The value at zero.** For `m > 0` and `n = m d` the reduced degree of `B`,
`(1/n) ∑_t (-1)^{|t|-1} / vol(P_t) = (-1)^{m-1} · q^{n(n+1)/2} √(q^{-c n²}) / (n (q^n - 1))`, where
`q` is the order of the residue field of `K` and `c` the conductor exponent of `ψ`. -/
theorem sum_cyclicTypes_div_measureReal_div (ψ : UnitaryAdditiveCharacter K)
    (e : B ≃ₐ[K] Matrix (Fin m) (Fin m) D) (φ : Bˣ ≃* (Matrix (Fin m) (Fin m) D)ˣ)
    (hφ : Continuous φ) (hφe : ∀ g : Bˣ, (φ g : Matrix (Fin m) (Fin m) D) = e g) (hm : 0 < m) :
    (∑ T ∈ cyclicTypes m, (-1 : ℝ) ^ (T.card - 1) /
        (reducedTraceUnitHaar K B ψ).real (φ ⁻¹' (parahoricUnits K D m T : Set _))) /
        ((m * CentralSimple.reducedDegree K D : ℕ) : ℝ) =
      (-1 : ℝ) ^ (m - 1) * eulerPoincareConstant (Nat.card 𝓀[K]) (additiveConductorExp ψ)
        (m * CentralSimple.reducedDegree K D) := by
  rw [sum_cyclicTypes_div_measureReal ψ e φ hφ hφe hm]
  unfold eulerPoincareConstant
  set μ := reducedTraceSelfDualMeasure K B ψ
  set d := CentralSimple.reducedDegree K D
  set x : ℝ := (Nat.card 𝓀[K] : ℝ)
  have hQ : (Nat.card (residue K D) : ℝ) = x ^ d := by
    rw [natCard_residue]
    push_cast
    rfl
  have hQ1 : (1 : ℝ) < x ^ d := by rw [← hQ]; exact_mod_cast one_lt_natCard_residue
  have hx0 : (0 : ℝ) ≤ x := Nat.cast_nonneg _
  have hx1 : 1 < x := by
    by_contra h
    exact absurd hQ1 (not_lt.mpr (pow_le_one₀ hx0 (not_lt.mp h)))
  have hd : 0 < d := by
    by_contra h
    rw [Nat.not_lt, Nat.le_zero] at h
    rw [h, pow_zero] at hQ1
    exact lt_irrefl _ hQ1
  have := reducedTraceSelfDualMeasure_isAddHaarMeasure K B ψ
  have hV : μ.real (algLattice K D e 0) = (x ^ d) ^ (m * m) * μ.real (algLattice K D e 1) := by
    have h := measure_algLattice_eq_card_mul μ e 0
      (by rw [zero_add]; exact (isOpen_algLattice e 1).measurableSet)
    rw [zero_add] at h
    rw [measureReal_def, h, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_natCast, hQ,
      measureReal_def]
  have hsq : μ.real (algLattice K D e 0) ^ 2 =
      (x ^ d) ^ ((m * m : ℤ) * (additiveConductorExp ψ * d + 1 - d)) := by
    rw [← hQ]
    exact measureReal_algLattice_zero_sq hm ψ e
  have hV0 : μ.real (algLattice K D e 0) ≠ 0 := by
    intro h0
    rw [h0, zero_pow two_ne_zero] at hsq
    exact (zpow_pos (by positivity) _).ne' hsq.symm
  have hkey := mul_pow_mul_sqrt_eq (by positivity : (0 : ℝ) < x) hm (additiveConductorExp ψ)
    measureReal_nonneg hsq
  have hxd : (x ^ d) ^ (m * m) ≠ 0 := by positivity
  have hxa : (x ^ d) ^ (m * (m - 1) / 2) ≠ 0 := by positivity
  have hxn : x ^ (m * d) - 1 ≠ 0 := (sub_pos.mpr (one_lt_pow₀ hx1 (by positivity))).ne'
  have hn : ((m * d : ℕ) : ℝ) ≠ 0 := by positivity
  have hV1 : μ.real (algLattice K D e 1) = μ.real (algLattice K D e 0) / (x ^ d) ^ (m * m) := by
    rw [hV, mul_div_cancel_left₀ _ hxd]
  have hb : x ^ (m * d * (m * d + 1) / 2) * √(x ^ (-(additiveConductorExp ψ * ((m * d : ℕ) : ℤ) ^ 2)))
      = (x ^ d) ^ (m * m) / (μ.real (algLattice K D e 0) * (x ^ d) ^ (m * (m - 1) / 2)) := by
    rw [eq_div_iff (mul_ne_zero hV0 hxa), ← hkey]
    ring
  have hQm : (x ^ d) ^ m = x ^ (m * d) := by rw [← pow_mul, mul_comm]
  rw [hQ, hV1, hQm, mul_div_assoc', hb]
  field_simp

end Volume

end Langlands.HarmonicAnalysis.EulerPoincare
