import Langlands.Endoscopy.GenericIntertwining.ArchimedeanLinearVolume
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanBCVolume

/-! # Comparison with ordinary entry measures on the inversion space -/

noncomputable section
set_option autoImplicit false
open Langlands.RealReductive Langlands.LinearLieGroup Module MeasureTheory
open scoped NNReal ENNReal _root_.Matrix
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
namespace Langlands.Endoscopy.GenericIntertwining
namespace SmoothModel

namespace SignedEntries
variable {V I J : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V]
  [BorelSpace V] [Fintype I] {e f : J → Dual ℝ V} {A D : Basis I ℝ V}

omit [MeasurableSpace V] [BorelSpace V] in
/-- Each active entry on a given axis sees the same absolute multiplier. -/
theorem same_factor (ha : SignedEntries e A) (hd : SignedEntries f D) (c : J → ℝˣ)
    (hf : ∀ j x, f j x = (c j : ℝ) * e j x) {i : I} {j l : J}
    (hj : e j (A i) ≠ 0) (hl : e l (A i) ≠ 0) : |(c j : ℝ)| = |(c l : ℝ)| := by
  obtain ⟨k,hk⟩ : ∃ k, A.repr (D k) i ≠ 0 := by
    by_contra! hn
    have h : e j (A i) = 0 := by
      calc
        e j (A i) = e j (∑ k, D.repr (A i) k • D k) := by rw [D.sum_repr]
        _ = 0 := by
          rw [map_sum]
          exact Finset.sum_eq_zero fun k _ => by rw [map_smul, ha.read hj, hn, zero_mul, smul_zero]
    exact hj h
  have h (t : J) (ht : e t (A i) ≠ 0) : |(c t : ℝ)| * |A.repr (D k) i| = 1 := by
    have hn : f t (D k) ≠ 0 := by
      rw [hf, ha.read ht]
      exact mul_ne_zero (c t).ne_zero (mul_ne_zero hk ht)
    have he := (hd t k hn).1
    rwa [hf, ha.read ht, abs_mul, abs_mul, (ha t i ht).1, mul_one] at he
  exact mul_right_cancel₀ (abs_ne_zero.mpr hk) ((h j hj).trans (h l hl).symm)

theorem weighted_addHaar (ha : SignedEntries e A) (hd : SignedEntries f D)
    (hs : ∀ v, (∀ j, f j v = 0) → v = 0) (c : J → ℝˣ)
    (hf : ∀ j x, f j x = (c j : ℝ) * e j x) (p : I → J) (hp : ∀ i, e (p i) (A i) ≠ 0) :
    D.addHaar = ENNReal.ofReal (∏ i, |(c (p i) : ℝ)|) • A.addHaar := by
  let s := fun i => (c (p i))⁻¹
  let B := A.unitsSMul s
  have hb : SignedEntries f B := by
    have eq (j : J) (i : I) : f j (B i) = (s i : ℝ) * ((c j : ℝ) * e j (A i)) := by
      unfold B
      rw [Basis.unitsSMul_apply, Units.smul_def, map_smul, smul_eq_mul, hf]
    have nz (j : J) (i : I) (h : f j (B i) ≠ 0) : e j (A i) ≠ 0 := by
      intro he
      exact h (by rw [eq, he, mul_zero, mul_zero])
    intro j i hi
    have hi' := nz j i hi
    refine ⟨?_, fun k hk => (ha j i hi').2 k (nz j k hk)⟩
    rw [eq, abs_mul, abs_mul, (ha j i hi').1, mul_one, ha.same_factor hd c hf hi' (hp i)]
    simp only [s, Units.val_inv_eq_inv_val, abs_inv]
    exact inv_mul_cancel₀ (abs_ne_zero.mpr (c (p i)).ne_zero)
  rw [addHaar_eq hs hd hb]
  let l := ContinuousLinearEquiv.refl ℝ V
  have he := CoordinateHaar.factor_of_units B A l (Equiv.refl I) s (by
    intro k
    simp only [B, Equiv.refl_symm, Equiv.refl_apply, Basis.unitsSMul_apply, Units.smul_def]
    rfl)
  have hm := CoordinateHaar.map_addHaar B A l (Equiv.refl I)
  rw [he] at hm
  simp only [s, Units.val_inv_eq_inv_val, abs_inv, Finset.prod_inv_distrib, inv_inv] at hm
  exact (Measure.map_id (μ := B.addHaar)).symm.trans hm
end SignedEntries

namespace EntryFrame
open WeylLift
variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type*} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P Q : ParabolicPair R} {J : Type*} {e f : J → Dual ℝ 𝔸}
  (A : EntryFrame Q e) (B : EntryFrame Q f) (w : WeylLift P Q)

private theorem has_entry (i : Fin (finrank ℝ w.reverseSpace)) :
    ∃ j, e j (A.bases.inversionBasis (unitLift Q) w i) ≠ 0 := by
  exact not_forall.mp (mt (A.separates w.reverseSpace _) ((A.bases.inversionBasis _ w).ne_zero i))

/-- One visible entry per real coordinate. -/
def pivot (i : Fin (finrank ℝ w.reverseSpace)) : J := (A.has_entry w i).choose

theorem moves_one (e : J → Dual ℝ 𝔸) (hw : w.rep = 1) : w.MovesEntries e e :=
  fun j => ⟨j,fun X => by rw [hw,R.ad_one]⟩

variable [MeasurableSpace w.domain] [BorelSpace w.domain] (r : ℝ≥0)
local instance (w : WeylLift P Q) : MeasurableSpace w.reverseSpace := borel _
local instance (w : WeylLift P Q) : BorelSpace w.reverseSpace := ⟨rfl⟩

theorem weighted_volume (c : J → ℝˣ) (hf : ∀ j X, f j X = (c j : ℝ) * e j X) :
    B.volume r w = ENNReal.ofReal (∏ i, |(c (A.pivot w i) : ℝ)|) • A.volume r w := by
  have he := SignedEntries.weighted_addHaar (A.inversion_entries _ w (moves_one (unitLift Q) e rfl))
    (B.inversion_entries _ w (moves_one (unitLift Q) f rfl)) (B.separates w.reverseSpace)
    c (fun j x => hf j x) (A.pivot w) (fun i => (A.has_entry w i).choose_spec)
  rw [volume, volume, RootBases.rootVolume, RootBases.rootVolume, he, smul_comm,
    Measure.map_smul _ w.expDomain.measurable.aemeasurable]

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] (D : Basis ι ℝ w.reverseSpace)

theorem integrable_iff (g : w.domain → E) :
    Integrable g (A.volume r w) ↔ Integrable g (w.coordinateQuotient D r) := by
  rw [volume, RootBases.rootVolume_eq_smul_coordinateQuotient _ _ _ _ D]
  exact integrable_smul_measure (ENNReal.ofReal_ne_zero_iff.mpr (A.bases.coordinateRatio_pos _ _ _))
    ENNReal.ofReal_ne_top

theorem integral_eq [NormedSpace ℝ E] (g : w.domain → E) :
    (∫ x, g x ∂A.volume r w) = A.bases.coordinateRatio (unitLift Q) w D •
      ∫ x, g x ∂w.coordinateQuotient D r := by
  rw [volume, RootBases.rootVolume_eq_smul_coordinateQuotient _ _ _ _ D, integral_smul_measure,
    ENNReal.toReal_ofReal (A.bases.coordinateRatio_pos _ _ _).le]
end EntryFrame
end SmoothModel

namespace ClassicalForm.MatrixFrame
open SmoothModel
variable {N : ℕ} {K : Type*} [RCLike K] [IsModuleTopology ℝ (Matrix (Fin N) (Fin N) K)]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup (Matrix (Fin N) (Fin N) K) G} {P Q : ParabolicPair R}
  {d : Fin N → Fin N → ℝˣ}

theorem volume_eq (A : EntryFrame Q (read 1)) (B : EntryFrame Q (read d))
    (w : WeylLift P Q) [MeasurableSpace w.domain] [BorelSpace w.domain] (r : ℝ≥0) :
    B.volume r w = ENNReal.ofReal (∏ i, |(d (A.pivot w i).1 (A.pivot w i).2.1 : ℝ)|) •
      A.volume r w := by
  apply A.weighted_volume B w r (fun a => d a.1 a.2.1)
  rintro ⟨i,j,t⟩ X
  simp only [read_eq, Pi.one_apply, Units.val_one, one_mul]

section Unitary
open SelfDualBlocks
variable {l : Fin N → ℤ} (hl : IsSelfDual l)

/-- Unweighted reference axes in the real unitary Lie algebra. -/
def unitaryRaw : EntryFrame (unitaryFlag l hl).pair (read 1) := by
  refine (of_form _ (unitary_scalar l hl) (unitaryLie N) ?_ (Or.inr fun _ => rfl)
    (d := 1) (fun _ _ => rfl) (fun _ _ => rfl)).frame
  intro i
  change (((-1 : ℂˣ) ^ i.rev.val : ℂˣ) : ℂ) = 1 ∨ (((-1 : ℂˣ) ^ i.rev.val : ℂˣ) : ℂ) = -1
  simp only [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]
  exact neg_one_pow_eq_or ℂ _

variable {T : ParabolicPair (unitaryReal N)} (w : WeylLift T (unitaryFlag l hl).pair)

def traceAxes : ℕ :=
  (Finset.univ.filter fun i => ((unitaryRaw hl).pivot w i).1 ≠
    ((unitaryRaw hl).pivot w i).2.1.rev).card

theorem unitary_volume [MeasurableSpace w.domain] [BorelSpace w.domain] (a : ℝˣ) :
    (unitaryFrame l hl).volume (RootSpectrum.realScale a) w =
      ENNReal.ofReal (Real.sqrt 2 ^ traceAxes hl w * Real.sqrt |a.val| ^ finrank ℝ w.reverseSpace) •
        (unitaryRaw hl).volume 1 w := by
  let A := unitaryRaw hl
  have he : (∏ i, |(unitaryWeight (A.pivot w i).1 (A.pivot w i).2.1 : ℝ)|) =
      Real.sqrt 2 ^ traceAxes hl w := by
    rw [traceAxes, ← Finset.prod_const, Finset.prod_filter]
    apply Finset.prod_congr rfl
    intro i _
    by_cases h : (A.pivot w i).1 = (A.pivot w i).2.1.rev <;>
      simp [unitaryWeight, h, A, abs_of_nonneg (Real.sqrt_nonneg _)] at *
  rw [volume_eq A, he, EntryFrame.volume, RootBases.real_rootVolume, smul_smul,
    ENNReal.ofReal_mul (by positivity)]
  rfl
end Unitary

section Odd
open SelfDualBlocks Langlands.Shimura
variable {n : ℕ} [IsModuleTopology ℝ (SplitBC.Mat .oddSO n K)]
  (hp : (AlgebraInvolution.ofStar : AlgebraInvolution ℝ (SplitBC.Mat .oddSO n K)).IsPositive)
  (l : SplitBC.Index .oddSO n → ℤ) (hl : IsSelfDual l)

def oddRaw : EntryFrame (bcFlag .oddSO n K hp l hl).pair (read 1) := by
  refine (of_form _ (bc_scalar K .oddSO n hp l hl) (bcLie .oddSO n K hp) ?_
    (Or.inl fun _ => rfl) (d := 1) (fun _ _ => rfl) (fun _ _ => rfl)).frame
  intro i
  left
  change (SplitBC.gramSign .oddSO n K i.rev : K) = 1
  simp [SplitBC.gramSign]

theorem odd_volume {T : ParabolicPair (bcGroup .oddSO n K hp)}
    (w : WeylLift T (bcFlag .oddSO n K hp l hl).pair)
    [MeasurableSpace w.domain] [BorelSpace w.domain] (r : ℝ≥0) :
    let A := oddRaw hp l hl
    (oddFrame K hp l hl).volume r w =
      ENNReal.ofReal (∏ i, |(oddWeight (A.pivot w i).1 (A.pivot w i).2.1 : ℝ)|) • A.volume r w :=
  volume_eq (oddRaw hp l hl) (oddFrame K hp l hl) w r
end Odd

end ClassicalForm.MatrixFrame
end Langlands.Endoscopy.GenericIntertwining
