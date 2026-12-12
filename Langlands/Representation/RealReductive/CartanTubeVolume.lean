import Langlands.Analysis.CompactChartPacking
import Langlands.Representation.RealReductive.IwasawaCompactRootBasis
import Langlands.Representation.RealReductive.ZeroGroupHaar

/-! # Haar measure of tubes on a closed positive chamber -/

noncomputable section

open MeasureTheory MeasureTheory.Measure Metric Set
open Langlands.LinearLieGroup Langlands.HaarPacking
open scoped ENNReal Pointwise

set_option autoImplicit false

universe u v

namespace Langlands.RealReductive.RealReductiveGroup.IwasawaCoordinates

attribute [local instance 100] LieRing.ofAssociativeRing

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (d : R.IwasawaCoordinates)

local notation "N₀" => R.iwasawaNilpotentSpace (d.direction : R.lieAlgebra)
local notation "K₀" => R.maximalCompact.subgroupOf R.zeroGroup

private theorem conjugation_exp_eigen {H Y : R.lieAlgebra} {α : ℝ}
    (h : (H : 𝔸) * Y - (Y : 𝔸) * H = α • (Y : 𝔸)) :
    unitConjugation (R.toUnits (R.exp H)) Y = Real.exp α • (Y : 𝔸) := by
  let := moduleNormedRing 𝔸
  let := moduleNormedAlgebra 𝔸
  let := NormedAlgebra.restrictScalars ℚ ℝ 𝔸
  have := moduleNormedRing_completeSpace 𝔸
  have hscalar (Z : 𝔸) (r : ℝ) : Z * algebraMap ℝ 𝔸 r = r • Z :=
    (Algebra.commute_algebraMap_right r Z).eq.trans (Algebra.smul_def r Z).symm
  have hs : SemiconjBy (Y : 𝔸) ((H : 𝔸) + algebraMap ℝ 𝔸 α) (H : 𝔸) := by
    change (Y : 𝔸) * ((H : 𝔸) + algebraMap ℝ 𝔸 α) = (H : 𝔸) * Y
    rw [mul_add, hscalar, add_comm, ← sub_eq_iff_eq_add.mp h]
  have he := hs.exp_right
  change (Y : 𝔸) * NormedSpace.exp ((H : 𝔸) + algebraMap ℝ 𝔸 α) =
    NormedSpace.exp (H : 𝔸) * Y at he
  rw [exp_add_of_commute' (Algebra.commute_algebraMap_right _ _),
    ← NormedSpace.map_exp (algebraMap ℝ 𝔸) (continuous_algebraMap ℝ 𝔸),
    ← Real.exp_eq_exp_ℝ, ← mul_assoc, hscalar] at he
  rw [unitConjugation_apply, R.coe_toUnits_exp, ← he, smul_mul_assoc, mul_assoc,
    ← R.coe_toUnits_exp, Units.mul_inv, mul_one]

private theorem continuous_orderedExp {n : ℕ} :
    letI := moduleNormedRing 𝔸
    letI := moduleNormedAlgebra 𝔸
    Continuous (fun X : Fin n → 𝔸 => (List.ofFn fun i => expUnit 𝔸 (X i)).prod) := by
  let := moduleNormedRing 𝔸
  let := moduleNormedAlgebra 𝔸
  have := moduleNormedRing_completeSpace 𝔸
  induction n with
  | zero => simpa only [List.ofFn_zero, List.prod_nil] using continuous_const
  | succ n ih =>
    simp only [List.ofFn_succ, List.prod_cons]
    exact ((continuous_expUnit 𝔸).comp (continuous_apply 0)).mul
      (ih.comp (continuous_pi fun i => continuous_apply i.succ))

/-- The tube about a split exponential in the closed positive chamber has Haar mass
bounded by a constant times `exp (2 * rho H)`. The constant may depend on the fixed
compact set on the right. -/
def CartanTubeVolumeStatement {n : ℕ} (α : Fin n → Module.Dual ℝ d.split)
    [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup] (μ : Measure R.zeroGroup)
    [μ.IsHaarMeasure] : Prop :=
  ∀ D : Set R.zeroGroup, IsCompact D → ∃ C : ℝ≥0∞, C < ∞ ∧
    ∀ (H : d.split), (∀ i, 0 ≤ α i H) → ∀ h : R.exp (H : R.lieAlgebra) ∈ R.zeroGroup,
      μ ((K₀ : Set R.zeroGroup) * ((⟨R.exp (H : R.lieAlgebra), h⟩ : R.zeroGroup) • D)) ≤
        C * ENNReal.ofReal (Real.exp (2 * d.rho H))

set_option maxHeartbeats 600000 in
theorem cartanTubeVolume {n : ℕ} (b : Module.Basis (Fin n) ℝ N₀)
    (α : Fin n → Module.Dual ℝ d.split)
    (hroot : ∀ i (H : d.split), ⁅(H : R.lieAlgebra), (b i : R.lieAlgebra)⁆ =
      α i H • (b i : R.lieAlgebra))
    (hrho : ∀ H, 2 * d.rho H = ∑ i, α i H)
    [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup] (μ : Measure R.zeroGroup)
    [μ.IsHaarMeasure] : d.CartanTubeVolumeStatement α μ := by
  classical
  let := moduleNormedRing 𝔸
  let := moduleNormedAlgebra 𝔸
  have := moduleNormedRing_completeSpace 𝔸
  let : T2Space G := R.t2Space
  let : LocallyCompactSpace R.zeroGroup := R.locallyCompactSpace_zeroGroup
  let : SecondCountableTopology R.zeroGroup := R.secondCountableTopology_zeroGroup
  let : MeasurableSpace K₀ := borel K₀
  let : BorelSpace K₀ := ⟨rfl⟩
  let L := R.compactToUnits.range
  let : MeasurableSpace L := borel L
  let : BorelSpace L := ⟨rfl⟩
  let e : L ≃ₜ* K₀ := (rangeHomeomorph R.isClosedEmbedding_compactToUnits).symm.trans
    R.maximalCompactZeroGroupEquiv
  have he (k : L) : R.toUnits (((e k : K₀) : R.zeroGroup) : G) = (k : 𝔸ˣ) := by
    change R.compactToUnits ((rangeHomeomorph R.isClosedEmbedding_compactToUnits).symm k) = _
    exact congrArg Subtype.val ((rangeHomeomorph R.isClosedEmbedding_compactToUnits).apply_symm_apply k)
  let : CompactSpace K₀ := R.maximalCompactZeroGroupEquiv.toHomeomorph.compactSpace
  let ν := HarishChandraSchwartz.normalizedHaar K₀
  let νL := Measure.map e.symm ν
  let : νL.IsHaarMeasure := e.symm.isHaarMeasure_map ν
  let hL : IsExpLieAlgebra L R.compactLieAlgebra :=
    isExpLieAlgebra_of_isClosed _ R.isClosed_compactToUnits_range
  obtain ⟨m, c, hc₀, hc₁⟩ := d.compactRootBasis b
  let idx : Fin m ⊕ Fin n ≃ Fin (m + n) := finSumFinEquiv
  let c' := c.reindex idx
  let ψ := e ∘ hL.prodExp (⇑c')
  have hcont : Continuous ψ := e.continuous.comp (hL.continuous_prodExp _)
  obtain ⟨r, density, invChart, _, hr, hδ, hδpos, _, hinv, _, _, _, hdens⟩ :=
    hL.exists_isChartDensity_prodExp νL c'
  have hinj : InjOn ψ (ball 0 r) := by
    intro x hx y hy hxy
    exact (hinv x hx).2.symm.trans ((congrArg invChart (e.injective hxy)).trans (hinv y hy).2)
  have hψdens : IsChartDensity ν ψ (ball 0 r) density := by
    intro S hS hm hi
    rw [← hdens S hS hm hi.of_comp]
    unfold νL
    have hem : MeasurableEmbedding (e.symm : K₀ → L) := e.symm.toHomeomorph.measurableEmbedding
    rw [hem.map_apply]
    change ν ((e ∘ hL.prodExp (⇑c')) '' S) = _
    rw [image_comp]
    exact congrArg ν (e.toEquiv.image_eq_preimage_symm _)
  have hK : IsCompact (univ : Set K₀) := isCompact_univ
  obtain ⟨ε, hε, c₀, hc₀pos, hpack⟩ :=
    compactChartPacking K₀ μ ν ψ hK hcont r density hr hδ hδpos hinj hψdens
  let f : R.zeroGroup →* 𝔸ˣ := R.toUnits.comp R.zeroGroup.subtype
  have hf : Topology.IsClosedEmbedding f :=
    R.isClosedEmbedding.comp R.isClosed_zeroGroup.isClosedEmbedding_subtypeVal
  let B := Icc (fun _ : Fin (m + n) => -ε) (fun _ => ε)
  let X : Fin m ⊕ Fin n → 𝔸 := Sum.elim (fun i => (c (Sum.inl i) : 𝔸))
    (fun i => ((b i : R.lieAlgebra) : 𝔸))
  let Y : Fin m ⊕ Fin n → 𝔸 := Sum.elim 0
    (fun i => -R.dagger ((b i : R.lieAlgebra) : 𝔸))
  let F (z : (Fin (m + n) → ℝ) × (Fin (m + n) → ℝ)) : 𝔸ˣ :=
    (List.ofFn fun i => expUnit 𝔸 (z.1 i • X (idx.symm i) + z.2 i • Y (idx.symm i))).prod
  have hF : Continuous F := continuous_orderedExp.comp (continuous_pi fun i =>
    (((continuous_apply i).comp continuous_fst).smul continuous_const).add
      (((continuous_apply i).comp continuous_snd).smul continuous_const))
  let C := f ⁻¹' (F '' (B ×ˢ B))⁻¹
  have hC : IsCompact C := hf.isCompact_preimage (((isCompact_Icc.prod isCompact_Icc).image hF).inv)
  intro D hD
  let total := ν univ * μ (C * D)
  have htotal : total ≠ ∞ := ENNReal.mul_ne_top (measure_ne_top ν univ) ((hC.mul hD).measure_lt_top.ne)
  refine ⟨total / ENNReal.ofReal c₀, ENNReal.div_lt_top htotal (ENNReal.ofReal_pos.mpr hc₀pos).ne', ?_⟩
  intro H hH hzero
  let a : R.zeroGroup := ⟨R.exp (H : R.lieAlgebra), hzero⟩
  let s : Fin m ⊕ Fin n → ℝ := Sum.elim (fun _ => 1) (fun i => Real.exp (-α i H))
  let scale : Fin (m + n) → ℝ := s ∘ idx.symm
  have hs (i : Fin m ⊕ Fin n) : 0 ≤ s i ∧ s i ≤ 1 := by
    cases i with
    | inl i => exact ⟨zero_le_one, le_rfl⟩
    | inr i => exact ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hH i))⟩
  have hconj (i : Fin m ⊕ Fin n) : unitConjugation (f a)⁻¹ (c i : 𝔸) =
      s i • X i + (s i)⁻¹ • Y i := by
    have hfa : (f a)⁻¹ = R.toUnits (R.exp (-(H : R.lieAlgebra))) := by
      change (R.toUnits (R.exp (H : R.lieAlgebra)))⁻¹ = _
      rw [R.exp_neg, map_inv]
    rw [hfa]
    have hself := R.mem_pSpace.mp (d.isMaximalAbelian.prop.1 H.property)
    cases i with
    | inl i =>
      have h := (hc₀ i H).neg_left.exp_left
      have hu : Commute (R.toUnits (R.exp (-(H : R.lieAlgebra))) : 𝔸) (c (Sum.inl i) : 𝔸) := by
        rw [R.coe_toUnits_exp]
        exact h
      rw [unitConjugation_eq_self hu]
      simp [s, X, Y]
    | inr i =>
      have h : (H : R.lieAlgebra) * (b i : R.lieAlgebra) -
          ((b i : R.lieAlgebra) : 𝔸) * (H : R.lieAlgebra) =
          α i H • ((b i : R.lieAlgebra) : 𝔸) :=
        congrArg Subtype.val (hroot i H)
      have hdag := congrArg R.dagger h
      simp only [R.dagger.linear.map_sub, R.dagger.apply_mul, R.dagger.apply_smul, hself] at hdag
      obtain ⟨Z, hZ⟩ : ∃ Z : R.lieAlgebra, (Z : 𝔸) = R.dagger ((b i : R.lieAlgebra) : 𝔸) :=
        ⟨R.daggerLie (b i : R.lieAlgebra), rfl⟩
      have hneg : ((-(H : R.lieAlgebra) : R.lieAlgebra) : 𝔸) * (b i : R.lieAlgebra) -
          ((b i : R.lieAlgebra) : 𝔸) * ((-(H : R.lieAlgebra) : R.lieAlgebra) : 𝔸) =
          (-α i H) • ((b i : R.lieAlgebra) : 𝔸) := by
        change -(H : 𝔸) * (b i : R.lieAlgebra) - ((b i : R.lieAlgebra) : 𝔸) * -(H : 𝔸) =
          (-α i H) • ((b i : R.lieAlgebra) : 𝔸)
        rw [neg_mul, mul_neg, neg_smul]
        convert congrArg Neg.neg h using 1
        abel
      have hnegdag : ((-(H : R.lieAlgebra) : R.lieAlgebra) : 𝔸) * Z -
          (Z : 𝔸) * ((-(H : R.lieAlgebra) : R.lieAlgebra) : 𝔸) = α i H • (Z : 𝔸) := by
        change -(H : 𝔸) * Z - (Z : 𝔸) * -(H : 𝔸) = α i H • (Z : 𝔸)
        rw [neg_mul, mul_neg, neg_sub_neg, hZ, hdag]
      rw [hc₁ i, ← hZ, map_sub, conjugation_exp_eigen hneg, conjugation_exp_eigen hnegdag]
      simp [s, X, Y, hZ, Real.exp_neg, smul_neg, sub_eq_add_neg]
  have htrap : ∀ x ∈ chartBox ε scale, a⁻¹ * (ψ x : R.zeroGroup)⁻¹ * a ∈ C := by
    intro x hx
    obtain ⟨hx₁, hx₂⟩ := hx
    have hxabs (i : Fin (m + n)) : |x i| ≤ ε * scale i := abs_le.mpr ⟨hx₁ i, hx₂ i⟩
    let u (i : Fin (m + n)) := x i * scale i
    let v (i : Fin (m + n)) := x i / scale i
    have hu (i : Fin (m + n)) : |u i| ≤ ε := by
      rw [abs_mul, abs_of_nonneg (show 0 ≤ scale i from (hs (idx.symm i)).1)]
      exact (mul_le_of_le_one_right (abs_nonneg _) (hs (idx.symm i)).2).trans
        ((hxabs i).trans (mul_le_of_le_one_right hε.le (hs (idx.symm i)).2))
    have hscale (i : Fin (m + n)) : 0 < scale i := by
      change 0 < s (idx.symm i)
      cases idx.symm i with
      | inl i => exact one_pos
      | inr i => exact Real.exp_pos _
    have hv (i : Fin (m + n)) : |v i| ≤ ε := by
      rw [abs_div, abs_of_pos (hscale i), div_le_iff₀ (hscale i)]
      exact hxabs i
    have hb (g : Fin (m + n) → ℝ) (hg : ∀ i, |g i| ≤ ε) : g ∈ B :=
      ⟨fun i => (abs_le.mp (hg i)).1, fun i => (abs_le.mp (hg i)).2⟩
    have hforward : f (a⁻¹ * (ψ x : R.zeroGroup) * a) = F (u, v) := by
      rw [map_mul, map_mul, map_inv]
      change (f a)⁻¹ * R.toUnits (((ψ x : K₀) : R.zeroGroup) : G) * f a = _
      rw [show R.toUnits (((ψ x : K₀) : R.zeroGroup) : G) = ↑(hL.prodExp (⇑c') x) from he _]
      let j : L →* 𝔸ˣ := (MulAut.conj (f a)⁻¹).toMonoidHom.comp L.subtype
      change j (hL.prodExp (⇑c') x) = _
      rw [IsExpLieAlgebra.prodExp, map_list_prod, List.map_ofFn]
      apply congrArg List.prod
      apply congrArg List.ofFn
      funext i
      change MulAut.conj (f a)⁻¹ (expUnit 𝔸 (x i • (c' i : 𝔸))) =
        expUnit 𝔸 (u i • X (idx.symm i) + v i • Y (idx.symm i))
      rw [← expUnit_unitConjugation, map_smul, Module.Basis.reindex_apply, hconj,
        smul_add, smul_smul, smul_smul]
      simp only [u, v, div_eq_mul_inv, scale, Function.comp_apply]
    change (f (a⁻¹ * (ψ x : R.zeroGroup)⁻¹ * a))⁻¹ ∈ F '' (B ×ˢ B)
    have hrev : (a⁻¹ * (ψ x : R.zeroGroup)⁻¹ * a)⁻¹ = a⁻¹ * (ψ x : R.zeroGroup) * a := by
      simp only [mul_inv_rev, inv_inv, mul_assoc]
    rw [← map_inv, hrev, hforward]
    exact ⟨(u, v), ⟨hb u hu, hb v hv⟩, rfl⟩
  have hprod : ∏ i, scale i = Real.exp (-(2 * d.rho H)) := by
    rw [show (∏ i, scale i) = ∏ i, s i from idx.symm.prod_comp s, Fintype.prod_sum_type]
    simp only [s, Sum.elim_inl, Sum.elim_inr, Finset.prod_const_one, one_mul, ← Real.exp_sum,
      ← Finset.sum_neg_distrib, hrho]
  have hbound := hpack scale (fun i => hs (idx.symm i)) a C D hD htrap
  rw [hprod, ENNReal.ofReal_mul hc₀pos.le] at hbound
  let positive := ENNReal.ofReal (Real.exp (2 * d.rho H))
  let negative := ENNReal.ofReal (Real.exp (-(2 * d.rho H)))
  have hpair : positive * negative = 1 := by
    dsimp [positive, negative]
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, add_neg_cancel,
      Real.exp_zero, ENNReal.ofReal_one]
  have hcancel : (ENNReal.ofReal c₀ * negative) * (positive / ENNReal.ofReal c₀) = 1 := by
    calc
      _ = (positive / ENNReal.ofReal c₀ * ENNReal.ofReal c₀) * negative := by ac_rfl
      _ = 1 := by
        rw [ENNReal.div_mul_cancel (ENNReal.ofReal_pos.mpr hc₀pos).ne' ENNReal.ofReal_ne_top, hpair]
  calc
    μ ((K₀ : Set R.zeroGroup) * (a • D)) =
        μ ((K₀ : Set R.zeroGroup) * (a • D)) * (ENNReal.ofReal c₀ * negative) *
          (positive / ENNReal.ofReal c₀) := by rw [mul_assoc, hcancel, mul_one]
    _ ≤ total * (positive / ENNReal.ofReal c₀) := mul_le_mul' hbound le_rfl
    _ = (total / ENNReal.ofReal c₀) * positive := by simp only [div_eq_mul_inv]; ac_rfl

end Langlands.RealReductive.RealReductiveGroup.IwasawaCoordinates
