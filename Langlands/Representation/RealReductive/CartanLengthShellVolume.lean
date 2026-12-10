import Batteries.Tactic.OpenPrivate
import Langlands.Representation.RealReductive.CartanLengthShellVolumeStatement
import Langlands.Representation.RealReductive.CartanLengthGeometry

/-! # Exact Haar growth on Cartan shells cut out by length and `rho` -/

noncomputable section

open Set Metric MeasureTheory
open scoped ENNReal Pointwise

set_option autoImplicit false

universe u v

namespace Langlands.RealReductive.RealReductiveGroup

open Langlands.LinearLieGroup

open private finite_box_cover from Langlands.Representation.RealReductive.CartanShellVolume

attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup A G)

namespace IwasawaCoordinates

variable {R} (d : R.IwasawaCoordinates)

local notation "K₀" => R.maximalCompact.subgroupOf R.zeroGroup
local notation "V" => (d.split.toSubmodule ⊓ R.lieZeroGroup : Submodule ℝ R.lieAlgebra)

set_option maxHeartbeats 600000 in
theorem cartanLengthShellVolume [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup] :
    d.CartanLengthShellVolumeStatement := by
  classical
  intro n b α hpos hroot hrho μ hμ
  let _ : μ.IsHaarMeasure := hμ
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
  let L (x : Fin m → ℝ) := R.cartanLength (E x : G)
  let inclusion : d.split →L[ℝ] R.pSpace :=
    (Submodule.inclusion (show d.split.toSubmodule ≤ R.pSpace from
      d.isMaximalAbelian.prop.1)).toContinuousLinearMap
  let P := inclusion.comp s
  have hP : Function.Injective P := fun _ _ h => e.injective (Subtype.ext
    (congrArg (fun Z : R.pSpace => (Z : R.lieAlgebra)) h))
  have hL : Continuous L :=
    R.continuous_cartanLength_of_traceForm.comp (continuous_subtype_val.comp hE)
  obtain ⟨C, hC, hcoercive⟩ := R.exists_norm_le_mul_cartanLength_exp P hP
  obtain ⟨B, hB⟩ := exists_nat_ge C
  have hLength (k₁ k₂ : K₀) (x : Fin m → ℝ) :
      R.cartanLength (((k₁ : R.zeroGroup) * E x * k₂ : R.zeroGroup) : G) = L x :=
    R.cartanLength_mul_exp_mul (R.maximalCompactZeroGroupEquiv.symm k₁)
      (R.maximalCompactZeroGroupEquiv.symm k₂) (P x)
  let cone : Set (Fin m → ℝ) := {x | ∀ i, 0 ≤ α i (s x)}
  have hclosed : IsClosed cone := by
    rw [show cone = ⋂ i, {x | 0 ≤ α i (s x)} by
      ext x
      simp [cone]]
    exact isClosed_iInter fun i =>
      isClosed_le continuous_const ((α i).continuous_of_finiteDimensional.comp s.continuous)
  let S (j l : ℕ) : Set (Fin m → ℝ) :=
    {x ∈ cone | ((l : ℝ) ≤ r x ∧ r x ≤ (l : ℝ) + 1) ∧
      ((j : ℝ) ≤ L x ∧ L x ≤ (j : ℝ) + 1)}
  have hS (j l : ℕ) (x : Fin m → ℝ) (hx : x ∈ S j l) : ‖x‖ ≤ (B * (j + 1) : ℕ) := by
    push_cast
    exact (hcoercive x).trans
      ((mul_le_mul_of_nonneg_left hx.2.2.2 hC.le).trans (mul_le_mul_of_nonneg_right hB (by positivity)))
  have hcompact (j l : ℕ) : IsCompact (S j l) := by
    have hc : IsClosed (S j l) := hclosed.inter
      (((isClosed_le continuous_const r.continuous).inter
        (isClosed_le r.continuous continuous_const)).inter
        ((isClosed_le continuous_const hL).inter (isClosed_le hL continuous_const)))
    exact (isCompact_closedBall (0 : Fin m → ℝ) (B * (j + 1) : ℕ)).of_isClosed_subset hc
      (fun x hx => by simpa [mem_closedBall, dist_zero_right] using hS j l x hx)
  have hshell (j l : ℕ) :
      d.cartanLengthShell α j l =
        (fun p : K₀ × ((Fin m → ℝ) × K₀) => (p.1 : R.zeroGroup) * E p.2.1 * p.2.2) ''
          (univ ×ˢ (S j l ×ˢ univ)) := by
    ext g
    constructor
    · rintro ⟨⟨H, hH, hc, hlo, hhi, k₁, k₂, rfl⟩, hlength⟩
      let x := e.symm ⟨(H : R.lieAlgebra), H.property, hH⟩
      have hx : e x = ⟨(H : R.lieAlgebra), H.property, hH⟩ := e.apply_symm_apply _
      have hx' : s x = H := by
        apply Subtype.ext
        exact congrArg (fun Z : V => (Z : R.lieAlgebra)) hx
      have hEx : E x = ⟨R.exp (H : R.lieAlgebra), (R.mem_lieZeroGroup_iff_exp _).mp hH⟩ :=
        Subtype.ext (congrArg (fun Z : V => R.exp (Z : R.lieAlgebra)) hx)
      refine ⟨(k₁, x, k₂), ⟨mem_univ _, ⟨⟨?_, ?_, ?_⟩, mem_univ _⟩⟩, ?_⟩
      · simpa only [cone, mem_ofPred_eq, hx'] using hc
      · change (l : ℝ) ≤ d.rho (s x) ∧ d.rho (s x) ≤ (l : ℝ) + 1
        rw [hx']
        exact ⟨hlo, hhi⟩
      · change (j : ℝ) ≤ R.cartanLength _ ∧ R.cartanLength _ ≤ (j : ℝ) + 1 at hlength
        rw [← hEx, hLength] at hlength
        exact hlength
      · simp only [hEx]
    · rintro ⟨⟨k₁, x, k₂⟩, ⟨-, ⟨hx, -⟩⟩, rfl⟩
      refine ⟨⟨s x, (e x).property.2, hx.1, hx.2.1.1, hx.2.1.2, k₁, k₂, rfl⟩, ?_⟩
      change (j : ℝ) ≤ R.cartanLength _ ∧ R.cartanLength _ ≤ (j : ℝ) + 1
      rw [hLength]
      exact hx.2.2
  refine ⟨fun j l => ?_, ?_, ?_⟩
  · rw [hshell]
    exact (isCompact_univ.prod ((hcompact j l).prod isCompact_univ)).image
      (((continuous_subtype_val.comp continuous_fst).mul
        (hE.comp (continuous_fst.comp continuous_snd))).mul
        (continuous_subtype_val.comp (continuous_snd.comp continuous_snd)))
  · apply eq_univ_of_forall
    intro g
    obtain ⟨H, hH, hc, k₁, k₂, hg⟩ := d.positiveCartanChamber b α hpos hroot g
    have hn : 0 ≤ d.rho H := by
      linarith [hrho H, Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) => hc i)]
    refine mem_iUnion.mpr ⟨⌊R.cartanLength (g : G)⌋₊,
      mem_iUnion.mpr ⟨⌊d.rho H⌋₊, ?_⟩⟩
    exact ⟨⟨H, hH, hc, Nat.floor_le hn, (Nat.lt_floor_add_one _).le,
      R.maximalCompactZeroGroupEquiv k₁, R.maximalCompactZeroGroupEquiv k₂, Subtype.ext hg⟩,
      Nat.floor_le (R.cartanLength_nonneg _), (Nat.lt_floor_add_one _).le⟩
  · let D := (E '' closedBall 0 1) * (K₀ : Set R.zeroGroup)
    have hK : IsCompact (K₀ : Set R.zeroGroup) := isCompact_iff_compactSpace.mpr inferInstance
    have hD : IsCompact D := ((isCompact_closedBall _ _).image hE).mul hK
    obtain ⟨C₀, hC₀, htube⟩ := d.cartanTubeVolume b α hroot hrho μ D hD
    let M : ℝ := (2 * (B : ℝ) + 1) ^ m
    refine ⟨C₀.toReal * M * Real.exp 2, ‖r‖ * B, by dsimp [M]; positivity, by positivity, ?_, ?_⟩
    · intro j l
      obtain ⟨T, hT, hcard, hcover⟩ := finite_box_cover (B * (j + 1)) (hS j l)
      let U (y : Fin m → ℝ) := (K₀ : Set R.zeroGroup) * (E y • D)
      have hsub : d.cartanLengthShell α j l ⊆ ⋃ y ∈ T, U y := by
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
          μ (U y) ≤ C₀ * ENNReal.ofReal (Real.exp (2 * ((l : ℝ) + 1))) := by
        have hy' : y ∈ S j l := hT hy
        refine (htube (s y) hy'.1 ((R.mem_lieZeroGroup_iff_exp _).mp (e y).property.2)).trans ?_
        gcongr
        exact hy'.2.1.2
      let Q : ℕ := (2 * (B * (j + 1)) + 1) ^ m
      have hQ : (Q : ℝ) ≤ M * ((j : ℝ) + 1) ^ m := by
        dsimp [Q, M]
        push_cast
        rw [← mul_pow]
        gcongr
        nlinarith [Nat.cast_nonneg (α := ℝ) j]
      calc
        _ ≤ ∑ y ∈ T, μ (U y) := (measure_mono hsub).trans (measure_biUnion_finset_le T U)
        _ ≤ ∑ _y ∈ T, C₀ * ENNReal.ofReal (Real.exp (2 * ((l : ℝ) + 1))) :=
          Finset.sum_le_sum hmass
        _ ≤ (Q : ℝ≥0∞) * (C₀ * ENNReal.ofReal (Real.exp (2 * ((l : ℝ) + 1)))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul' (by exact_mod_cast hcard) le_rfl
        _ = ENNReal.ofReal (C₀.toReal * ((Q : ℝ) * Real.exp (2 * ((l : ℝ) + 1)))) := by
          rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hC₀.ne,
            ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
          ac_rfl
        _ ≤ ENNReal.ofReal (C₀.toReal * (M * ((j : ℝ) + 1) ^ m *
              Real.exp (2 * ((l : ℝ) + 1)))) := by
          exact ENNReal.ofReal_le_ofReal (by gcongr)
        _ = _ := by
          rw [mul_add, mul_one, Real.exp_add]
          congr 1
          ring
    · intro j l h
      rw [hshell] at h
      obtain ⟨g, ⟨⟨k₁, x, k₂⟩, ⟨-, ⟨hx, -⟩⟩, _⟩⟩ := h
      calc
        (l : ℝ) ≤ r x := hx.2.1.1
        _ ≤ ‖r x‖ := le_abs_self _
        _ ≤ ‖r‖ * ‖x‖ := r.le_opNorm x
        _ ≤ (‖r‖ * (B : ℝ)) * ((j : ℝ) + 1) := by
          rw [mul_assoc]
          apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
          simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one] using hS j l x hx

end IwasawaCoordinates
end Langlands.RealReductive.RealReductiveGroup
