import Langlands.Representation.RealReductive.CartanTubeVolume
import Langlands.Representation.RealReductive.PositiveCartanChamber
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Int.Interval

/-! # Haar growth on Cartan shells -/

noncomputable section

open Set Metric MeasureTheory
open scoped ENNReal Pointwise

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup.IwasawaCoordinates

open Langlands.LinearLieGroup

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

private theorem norm_le_mul_of_pos_on_cone {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [ProperSpace E] {S : Set E} (hS : IsClosed S)
    (hsmul : ∀ (t : ℝ), 0 ≤ t → ∀ x ∈ S, t • x ∈ S)
    (f : E →L[ℝ] ℝ) (hpos : ∀ x ∈ S, x ≠ 0 → 0 < f x) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ S, ‖x‖ ≤ C * f x := by
  let U := S ∩ sphere 0 1
  have hU : IsCompact U := (isCompact_sphere _ _).inter_left hS
  by_cases hn : U.Nonempty
  · obtain ⟨x₀, hx₀, hmin⟩ := hU.exists_isMinOn hn f.continuous.continuousOn
    have hn₀ : ‖x₀‖ = 1 := by simpa [U, mem_sphere, dist_zero_right] using hx₀.2
    have h₀ := hpos x₀ hx₀.1 (by intro h; simp [h] at hn₀)
    refine ⟨(f x₀)⁻¹, inv_pos.mpr h₀, fun x hx => ?_⟩
    by_cases hz : x = 0
    · simp [hz]
    have hp : 0 < ‖x‖ := norm_pos_iff.mpr hz
    have hy : ‖x‖⁻¹ • x ∈ U := by
      refine ⟨hsmul _ (inv_nonneg.mpr hp.le) x hx, ?_⟩
      rw [mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp.le),
        inv_mul_cancel₀ hp.ne']
    have hle : f x₀ ≤ f (‖x‖⁻¹ • x) := hmin hy
    rw [map_smul, smul_eq_mul, ← div_eq_inv_mul, le_div_iff₀ hp] at hle
    rwa [← div_eq_inv_mul, le_div_iff₀ h₀, mul_comm]
  · refine ⟨1, zero_lt_one, fun x hx => ?_⟩
    have hz : x = 0 := by
      by_contra h
      have hp : 0 < ‖x‖ := norm_pos_iff.mpr h
      apply hn
      refine ⟨‖x‖⁻¹ • x, hsmul _ (inv_nonneg.mpr hp.le) x hx, ?_⟩
      rw [mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp.le),
        inv_mul_cancel₀ hp.ne']
    simp [hz]

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup A G} (d : R.IwasawaCoordinates)

local notation "N₀" => R.iwasawaNilpotentSpace (d.direction : R.lieAlgebra)
local notation "K₀" => R.maximalCompact.subgroupOf R.zeroGroup
local notation "V" => (d.split.toSubmodule ⊓ R.lieZeroGroup : Submodule ℝ R.lieAlgebra)

private theorem eq_zero_of_mem_splitComponent_of_lieZeroGroup (hR : R.IsInnerType)
    {H : R.lieAlgebra} (hH : H ∈ R.lieZeroGroup) (hcentral : H ∈ R.lieSplitComponent) :
    H = 0 := by
  have hg := (R.mem_lieZeroGroup_iff_exp H).mp hH
  have hs := R.exp_mem_splitComponent hcentral
  obtain ⟨e, he⟩ := ((splitComponentProduct A G R).2.2 hR).1.2
  have heq : e (⟨R.exp H, hg⟩, 1) = e (1, ⟨R.exp H, hs⟩) := by simp [he]
  have h₁ := congrArg (fun x : R.zeroGroup × R.splitComponent => ((x.1 : R.zeroGroup) : G))
    (e.injective heq)
  obtain ⟨p, hp⟩ := (cartanDecomposition A G R).1
  have h₂ : p (1, ⟨H, (R.mem_lieSplitComponent.mp hcentral).1⟩) = p (1, 0) := by
    simp only [hp, R.cartanMap_apply, OneMemClass.coe_one, one_mul, ZeroMemClass.coe_zero, R.exp_zero]
    exact h₁
  exact congrArg (fun x : R.maximalCompact × R.pSpace => (x.2 : R.lieAlgebra)) (p.injective h₂)

private theorem rho_pos_of_mem_chamber {n : ℕ} (hR : R.IsInnerType)
    (b : Module.Basis (Fin n) ℝ N₀) (α : Fin n → Module.Dual ℝ d.split)
    (hroot : ∀ i (H : d.split), ⁅(H : R.lieAlgebra), (b i : R.lieAlgebra)⁆ =
      α i H • (b i : R.lieAlgebra))
    (hrho : ∀ H, 2 * d.rho H = ∑ i, α i H)
    {H : d.split} (hH : (H : R.lieAlgebra) ∈ R.lieZeroGroup)
    (hchamber : ∀ i, 0 ≤ α i H) (hne : H ≠ 0) : 0 < d.rho H := by
  have hnonneg : 0 ≤ d.rho H := by
    have h := Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) => hchamber i)
    linarith [hrho H]
  by_contra! h
  have hs : ∑ i, α i H = 0 := by linarith [hrho H]
  have hvanish (i : Fin n) : α i H = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun j (_ : j ∈ Finset.univ) => hchamber j)).mp hs
      i (Finset.mem_univ _)
  let T := LieAlgebra.ad ℝ R.lieAlgebra (H : R.lieAlgebra)
  have hbn : N₀ ≤ LinearMap.ker T := by
    have hTb : T.comp (N₀).subtype = 0 := by
      apply b.ext
      intro i
      change ⁅(H : R.lieAlgebra), (b i : R.lieAlgebra)⁆ = 0
      rw [hroot i H, hvanish i, zero_smul]
    intro X hX
    exact LinearMap.congr_fun hTb ⟨X, hX⟩
  have hk : Module.End.eigenspace (LieAlgebra.ad ℝ R.lieAlgebra (d.direction : R.lieAlgebra)) 0 ≤
      LinearMap.ker T := by
    intro X hX
    change ⁅(H : R.lieAlgebra), X⁆ = 0
    exact (d.isRegular X).mp
      (by simpa only [LieAlgebra.ad_apply, zero_smul] using Module.End.mem_eigenspace_iff.mp hX) H
  have hdag : (N₀).map R.daggerLie ≤ LinearMap.ker T := by
    rintro _ ⟨X, hX, rfl⟩
    have hComm : (H : A) * (X : A) = (X : A) * (H : A) :=
      sub_eq_zero.mp (congrArg Subtype.val (show ⁅(H : R.lieAlgebra), X⁆ = 0 from hbn hX))
    have hd := congrArg R.dagger hComm
    rw [R.dagger.apply_mul, R.dagger.apply_mul,
      R.mem_pSpace.mp (d.isMaximalAbelian.prop.1 H.property)] at hd
    apply Subtype.ext
    change (H : A) * R.dagger (X : A) - R.dagger (X : A) * (H : A) = 0
    exact sub_eq_zero.mpr hd.symm
  have hall : (⊤ : Submodule ℝ R.lieAlgebra) ≤ LinearMap.ker T := by
    rw [← R.iwasawaNilpotentSpace_sup_zero_sup_dagger_eq_top
      (d.isMaximalAbelian.prop.1 d.direction.property)]
    exact sup_le (sup_le hbn hk) hdag
  have hcentral : (H : R.lieAlgebra) ∈ R.lieSplitComponent := by
    refine R.mem_lieSplitComponent_iff_commute.mpr ⟨R.mem_pSpace.mp
      (d.isMaximalAbelian.prop.1 H.property), fun Y => ?_⟩
    exact sub_eq_zero.mp (congrArg Subtype.val
      (show ⁅(H : R.lieAlgebra), Y⁆ = 0 from hall Submodule.mem_top))
  exact hne (Subtype.ext (eq_zero_of_mem_splitComponent_of_lieZeroGroup hR hH hcentral))

private theorem finite_box_cover {m : ℕ} (M : ℕ) {S : Set (Fin m → ℝ)}
    (hS : ∀ x ∈ S, ‖x‖ ≤ M) :
    ∃ T : Finset (Fin m → ℝ), (↑T : Set (Fin m → ℝ)) ⊆ S ∧
      T.card ≤ (2 * M + 1) ^ m ∧ ∀ x ∈ S, ∃ y ∈ T, ‖x - y‖ ≤ 1 := by
  classical
  let J := Fin m → Set.Icc (-(M : ℤ)) (M : ℤ)
  let I := {j : J // ∃ x ∈ S, ∀ i, ⌊x i⌋ = (j i : ℤ)}
  let center (j : I) := j.property.choose
  have hcenter (j : I) := j.property.choose_spec
  refine ⟨Finset.univ.image center, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp (show x ∈ Finset.univ.image center from hx)
    exact (hcenter j).1
  · calc
      _ ≤ Fintype.card I := Finset.card_image_le.trans_eq Finset.card_univ
      _ ≤ Fintype.card J := Fintype.card_le_of_injective Subtype.val Subtype.val_injective
      _ = (2 * M + 1) ^ m := by
        change Fintype.card (Fin m → Set.Icc (-(M : ℤ)) (M : ℤ)) = _
        rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_Icc, Int.card_Icc]
        congr 1
        omega
  · intro x hx
    have hxM := (pi_norm_le_iff_of_nonneg (Nat.cast_nonneg M)).mp (hS x hx)
    let j (i : Fin m) : Set.Icc (-(M : ℤ)) (M : ℤ) := ⟨⌊x i⌋, by
      have hi := abs_le.mp (by simpa only [Real.norm_eq_abs] using hxM i)
      refine ⟨Int.le_floor.mpr ?_, ?_⟩
      · exact_mod_cast hi.1
      · exact_mod_cast (Int.floor_le (x i)).trans hi.2⟩
    let j' : I := ⟨j, x, hx, fun _ => rfl⟩
    refine ⟨center j', Finset.mem_image.mpr ⟨j', Finset.mem_univ _, rfl⟩,
      (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_⟩
    rw [Pi.sub_apply, Real.norm_eq_abs, abs_le]
    have he : ⌊center j' i⌋ = ⌊x i⌋ := (hcenter j').2 i
    have hy₀ := Int.floor_le (center j' i)
    have hy₁ := Int.lt_floor_add_one (center j' i)
    rw [he] at hy₀ hy₁
    constructor <;> linarith [Int.floor_le (x i), Int.lt_floor_add_one (x i)]

/-- The Cartan shell between the levels `j` and `j + 1` of `rho` in the positive
chamber of the split Lie algebra of `⁰G`. -/
def cartanShell {n : ℕ} (α : Fin n → Module.Dual ℝ d.split) (j : ℕ) : Set R.zeroGroup :=
  {g | ∃ (H : d.split) (hH : (H : R.lieAlgebra) ∈ R.lieZeroGroup),
    (∀ i, 0 ≤ α i H) ∧ (j : ℝ) ≤ d.rho H ∧ d.rho H ≤ (j : ℝ) + 1 ∧
      ∃ k₁ k₂ : K₀, g = (k₁ : R.zeroGroup) *
        (⟨R.exp (H : R.lieAlgebra), (R.mem_lieZeroGroup_iff_exp _).mp hH⟩ : R.zeroGroup) * k₂}

/-- The Cartan shells are compact, cover `⁰G`, and satisfy a Haar mass bound
with every exponential rate strictly greater than two. -/
def CartanShellVolumeStatement {n : ℕ} (α : Fin n → Module.Dual ℝ d.split)
    [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup] (μ : Measure R.zeroGroup)
    [μ.IsHaarMeasure] : Prop :=
  (∀ j, IsCompact (d.cartanShell α j)) ∧ (⋃ j, d.cartanShell α j = univ) ∧
    ∀ a : ℝ, 2 < a → ∃ C : ℝ, 0 ≤ C ∧
      ∀ j, μ (d.cartanShell α j) ≤ ENNReal.ofReal (C * Real.exp (a * j))

private theorem box_count_le_exp (B m j : ℕ) {a : ℝ} (ha : 2 < a) :
    (((2 * (B * (j + 1)) + 1) ^ m : ℕ) : ℝ) * Real.exp (2 * ((j : ℝ) + 1)) ≤
      ((2 * (B : ℝ) + 1) ^ m * ((m.factorial : ℝ) / (a - 2) ^ m) * Real.exp a) *
        Real.exp (a * j) := by
  have hj : 0 ≤ (j : ℝ) := Nat.cast_nonneg _
  have hd : 0 < a - 2 := sub_pos.mpr ha
  have hf : 0 < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hseries := (div_le_iff₀ hf).mp
    (Real.pow_div_factorial_le_exp ((a - 2) * ((j : ℝ) + 1))
      (mul_nonneg hd.le (by positivity)) m)
  rw [mul_pow] at hseries
  have hpow : ((j : ℝ) + 1) ^ m ≤ (m.factorial : ℝ) / (a - 2) ^ m *
      Real.exp ((a - 2) * ((j : ℝ) + 1)) := by
    calc
      _ = ((a - 2) ^ m * ((j : ℝ) + 1) ^ m) / (a - 2) ^ m :=
        (mul_div_cancel_left₀ _ (pow_pos hd _).ne').symm
      _ ≤ (Real.exp ((a - 2) * ((j : ℝ) + 1)) * (m.factorial : ℝ)) / (a - 2) ^ m :=
        div_le_div_of_nonneg_right hseries (pow_nonneg hd.le _)
      _ = _ := by ring
  push_cast
  calc
    _ ≤ ((2 * (B : ℝ) + 1) * ((j : ℝ) + 1)) ^ m * Real.exp (2 * ((j : ℝ) + 1)) := by
      gcongr
      nlinarith
    _ ≤ ((2 * (B : ℝ) + 1) ^ m * ((m.factorial : ℝ) / (a - 2) ^ m) *
          Real.exp ((a - 2) * ((j : ℝ) + 1))) * Real.exp (2 * ((j : ℝ) + 1)) := by
      rw [mul_pow]
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = _ := by
      rw [mul_assoc ((2 * (B : ℝ) + 1) ^ m * ((m.factorial : ℝ) / (a - 2) ^ m)),
        ← Real.exp_add, show (a - 2) * ((j : ℝ) + 1) + 2 * ((j : ℝ) + 1) = a + a * j by ring,
        Real.exp_add, ← mul_assoc]

set_option maxHeartbeats 600000 in
theorem cartanShellVolume {n : ℕ} (hR : R.IsInnerType) (b : Module.Basis (Fin n) ℝ N₀)
    (α : Fin n → Module.Dual ℝ d.split) (hpos : ∀ i, 0 < α i d.direction)
    (hroot : ∀ i (H : d.split), ⁅(H : R.lieAlgebra), (b i : R.lieAlgebra)⁆ =
      α i H • (b i : R.lieAlgebra))
    (hrho : ∀ H, 2 * d.rho H = ∑ i, α i H)
    [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup] (μ : Measure R.zeroGroup)
    [μ.IsHaarMeasure] : d.CartanShellVolumeStatement α μ := by
  classical
  let := moduleNormedRing A
  let := moduleNormedAlgebra A
  let : T2Space G := R.t2Space
  let : CompactSpace R.maximalCompact := isCompact_iff_compactSpace.mp R.isMaximalCompact.1
  let : CompactSpace K₀ := R.maximalCompactZeroGroupEquiv.toHomeomorph.compactSpace
  let m := Module.finrank ℝ V
  let e : (Fin m → ℝ) ≃L[ℝ] V := (Module.finBasis ℝ V).equivFun.symm.toContinuousLinearEquiv
  let s : (Fin m → ℝ) →L[ℝ] d.split :=
    (Submodule.inclusion (show V ≤ d.split.toSubmodule from inf_le_left)).toContinuousLinearMap.comp
      e.toContinuousLinearMap
  let r : (Fin m → ℝ) →L[ℝ] ℝ := d.rho.toContinuousLinearMap.comp s
  let E (x : Fin m → ℝ) : R.zeroGroup :=
    ⟨R.exp (e x : R.lieAlgebra), (R.mem_lieZeroGroup_iff_exp _).mp (e x).property.2⟩
  have hE : Continuous E :=
    (R.continuous_exp.comp (continuous_subtype_val.comp e.continuous)).subtype_mk _
  have hEin (x y : Fin m → ℝ) : E (x + y) = E x * E y := by
    apply Subtype.ext
    change R.exp (e (x + y) : R.lieAlgebra) = R.exp (e x : R.lieAlgebra) * R.exp (e y : R.lieAlgebra)
    rw [map_add, AddMemClass.coe_add]
    exact R.exp_add_of_commute (sub_eq_zero.mp
      (congrArg (fun Z : d.split => ((Z : R.lieAlgebra) : A))
        (d.isMaximalAbelian.prop.2.trivial (s x) (s y))))
  let cone : Set (Fin m → ℝ) := {x | ∀ i, 0 ≤ α i (s x)}
  have hclosed : IsClosed cone := by
    rw [show cone = ⋂ i, {x | 0 ≤ α i (s x)} by
      ext x
      simp [cone]]
    exact isClosed_iInter fun i =>
      isClosed_le continuous_const ((α i).continuous_of_finiteDimensional.comp s.continuous)
  obtain ⟨C, hC, hcoercive⟩ := norm_le_mul_of_pos_on_cone hclosed (by
    intro t ht x hx i
    rw [map_smul, map_smul, smul_eq_mul]
    exact mul_nonneg ht (hx i)) r (by
    intro x hx hne
    exact d.rho_pos_of_mem_chamber hR b α hroot hrho (e x).property.2 hx (by
      intro hz
      apply hne
      apply e.injective
      rw [map_zero]
      exact Subtype.ext (congrArg (fun H : d.split => (H : R.lieAlgebra)) hz)))
  obtain ⟨B, hB⟩ := exists_nat_ge C
  let S (j : ℕ) : Set (Fin m → ℝ) := {x ∈ cone | (j : ℝ) ≤ r x ∧ r x ≤ (j : ℝ) + 1}
  have hS (j : ℕ) (x : Fin m → ℝ) (hx : x ∈ S j) : ‖x‖ ≤ (B * (j + 1) : ℕ) := by
    push_cast
    exact (hcoercive x hx.1).trans
      ((mul_le_mul_of_nonneg_left hx.2.2 hC.le).trans (mul_le_mul_of_nonneg_right hB (by positivity)))
  have hcompact (j : ℕ) : IsCompact (S j) := by
    have hc : IsClosed (S j) :=
      hclosed.inter ((isClosed_le continuous_const r.continuous).inter
        (isClosed_le r.continuous continuous_const))
    exact (isCompact_closedBall (0 : Fin m → ℝ) (B * (j + 1) : ℕ)).of_isClosed_subset hc
      (fun x hx => by simpa [mem_closedBall, dist_zero_right] using hS j x hx)
  have hshell (j : ℕ) :
      d.cartanShell α j =
        (fun p : K₀ × ((Fin m → ℝ) × K₀) => (p.1 : R.zeroGroup) * E p.2.1 * p.2.2) ''
          (univ ×ˢ (S j ×ˢ univ)) := by
    ext g
    constructor
    · rintro ⟨H, hH, hc, hlo, hhi, k₁, k₂, rfl⟩
      let x := e.symm ⟨(H : R.lieAlgebra), H.property, hH⟩
      have hx : e x = ⟨(H : R.lieAlgebra), H.property, hH⟩ := e.apply_symm_apply _
      have hx' : s x = H := by
        apply Subtype.ext
        exact congrArg (fun Z : V => (Z : R.lieAlgebra)) hx
      refine ⟨(k₁, x, k₂), ⟨mem_univ _, ⟨⟨?_, ?_, ?_⟩, mem_univ _⟩⟩, ?_⟩
      · simpa only [cone, mem_ofPred_eq, hx'] using hc
      · change (j : ℝ) ≤ d.rho (s x)
        rw [hx']
        exact hlo
      · change d.rho (s x) ≤ (j : ℝ) + 1
        rw [hx']
        exact hhi
      · exact congrArg (fun z : R.zeroGroup => (k₁ : R.zeroGroup) * z * k₂)
          (Subtype.ext (congrArg (fun Z : V => R.exp (Z : R.lieAlgebra)) hx))
    · rintro ⟨⟨k₁, x, k₂⟩, ⟨-, ⟨hx, -⟩⟩, rfl⟩
      exact ⟨s x, (e x).property.2, hx.1, hx.2.1, hx.2.2, k₁, k₂, rfl⟩
  refine ⟨fun j => ?_, ?_, ?_⟩
  · rw [hshell]
    exact (isCompact_univ.prod ((hcompact j).prod isCompact_univ)).image
      (((continuous_subtype_val.comp continuous_fst).mul
        (hE.comp (continuous_fst.comp continuous_snd))).mul
        (continuous_subtype_val.comp (continuous_snd.comp continuous_snd)))
  · apply eq_univ_of_forall
    intro g
    obtain ⟨H, hH, hc, k₁, k₂, hg⟩ := d.positiveCartanChamber b α hpos hroot g
    have hn : 0 ≤ d.rho H := by
      linarith [hrho H, Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) => hc i)]
    exact mem_iUnion.mpr ⟨⌊d.rho H⌋₊, H, hH, hc, Nat.floor_le hn, (Nat.lt_floor_add_one _).le,
      R.maximalCompactZeroGroupEquiv k₁, R.maximalCompactZeroGroupEquiv k₂, Subtype.ext hg⟩
  · let D := (E '' closedBall 0 1) * (K₀ : Set R.zeroGroup)
    have hK : IsCompact (K₀ : Set R.zeroGroup) := isCompact_iff_compactSpace.mpr inferInstance
    have hD : IsCompact D := ((isCompact_closedBall _ _).image hE).mul hK
    obtain ⟨C₀, hC₀, htube⟩ := d.cartanTubeVolume b α hroot hrho μ D hD
    intro a ha
    let M := (2 * (B : ℝ) + 1) ^ m * ((m.factorial : ℝ) / (a - 2) ^ m) * Real.exp a
    refine ⟨C₀.toReal * M, mul_nonneg ENNReal.toReal_nonneg (by dsimp [M]; positivity), fun j => ?_⟩
    obtain ⟨T, hT, hcard, hcover⟩ := finite_box_cover (B * (j + 1)) (hS j)
    let U (y : Fin m → ℝ) := (K₀ : Set R.zeroGroup) * (E y • D)
    have hsub : d.cartanShell α j ⊆ ⋃ y ∈ T, U y := by
      rw [hshell]
      rintro _ ⟨⟨k₁, x, k₂⟩, ⟨-, ⟨hx, -⟩⟩, rfl⟩
      obtain ⟨y, hy, hxy⟩ := hcover x hx
      refine mem_iUnion.mpr ⟨y, mem_iUnion.mpr ⟨hy, ?_⟩⟩
      refine ⟨(k₁ : R.zeroGroup), k₁.property, E y * (E (x - y) * k₂), ?_, ?_⟩
      · exact ⟨E (x - y) * k₂, ⟨E (x - y), ⟨x - y, by simpa [dist_zero_right] using hxy, rfl⟩,
          (k₂ : R.zeroGroup), k₂.property, rfl⟩, rfl⟩
      · rw [← mul_assoc (E y), ← hEin, add_comm y, sub_add_cancel]
        exact (mul_assoc (k₁ : R.zeroGroup) (E x) (k₂ : R.zeroGroup)).symm
    have hmass (y : Fin m → ℝ) (hy : y ∈ T) :
        μ (U y) ≤ C₀ * ENNReal.ofReal (Real.exp (2 * ((j : ℝ) + 1))) := by
      have hy' : y ∈ S j := hT hy
      refine (htube (s y) hy'.1 ((R.mem_lieZeroGroup_iff_exp _).mp (e y).property.2)).trans ?_
      gcongr
      exact hy'.2.2
    let L : ℕ := (2 * (B * (j + 1)) + 1) ^ m
    calc
      _ ≤ ∑ y ∈ T, μ (U y) := (measure_mono hsub).trans (measure_biUnion_finset_le T U)
      _ ≤ ∑ _y ∈ T, C₀ * ENNReal.ofReal (Real.exp (2 * ((j : ℝ) + 1))) :=
        Finset.sum_le_sum hmass
      _ ≤ (L : ℝ≥0∞) * (C₀ * ENNReal.ofReal (Real.exp (2 * ((j : ℝ) + 1)))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul' (by exact_mod_cast hcard) le_rfl
      _ = ENNReal.ofReal (C₀.toReal * ((L : ℝ) * Real.exp (2 * ((j : ℝ) + 1)))) := by
        rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hC₀.ne,
          ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
        ac_rfl
      _ ≤ ENNReal.ofReal (C₀.toReal * M * Real.exp (a * j)) := by
        rw [mul_assoc C₀.toReal]
        exact ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_left (box_count_le_exp B m j ha) ENNReal.toReal_nonneg)

end Langlands.RealReductive.RealReductiveGroup.IwasawaCoordinates
