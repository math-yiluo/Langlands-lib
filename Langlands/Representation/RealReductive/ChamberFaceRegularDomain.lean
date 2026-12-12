import Langlands.Representation.RealReductive.ChamberRadialRoots

/-! # The regular domain near a chamber face -/

noncomputable section

open Langlands.Shimura
open scoped BigOperators

set_option autoImplicit false

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Langlands.RealReductive.ParabolicPair

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)

local notation "J" => P.simpleRestrictedRoots

/-- The linear form of a positive root on the simple-root logarithmic coordinates. -/
def radialRootLogarithm (α : P.positiveRoots) (z : J → ℂ) : ℂ :=
  ∑ j, (P.simpleRootMultiplicity α j : ℂ) * z j

theorem radialRootMonomial_exp (α : P.positiveRoots) (z : J → ℂ) :
    P.radialRootMonomial α (fun j => Complex.exp (z j)) =
      Complex.exp (P.radialRootLogarithm α z) := by
  simp only [radialRootMonomial, radialRootLogarithm, Complex.exp_sum, Complex.exp_nat_mul]

theorem radialRootLogarithm_re (α : P.positiveRoots) (z : J → ℂ) :
    (P.radialRootLogarithm α z).re = ∑ j, (P.simpleRootMultiplicity α j : ℝ) * (z j).re := by
  simp only [radialRootLogarithm, Complex.re_sum, Complex.mul_re, Complex.natCast_re,
    Complex.natCast_im, zero_mul, sub_zero]

theorem exists_simpleRootMultiplicity_ne_zero (α : P.positiveRoots) :
    ∃ j, P.simpleRootMultiplicity α j ≠ 0 := by
  by_contra! h
  exact α.property.1.1 (by simpa only [h, zero_nsmul, Finset.sum_const_zero] using
    P.sum_simpleRootMultiplicity α)

theorem radialRootLogarithm_congr_compl (α : P.positiveRoots) {S : Set J}
    (hα : ∀ j ∈ S, P.simpleRootMultiplicity α j = 0) {z w : J → ℂ}
    (hzw : ∀ j ∉ S, z j = w j) :
    P.radialRootLogarithm α z = P.radialRootLogarithm α w := by
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : j ∈ S
  · simp [hα j hj]
  · rw [hzw j hj]

/-- A depth greater than the total simple-root multiplicity of each positive root. -/
def chamberFaceDepth : ℝ :=
  letI : Fintype P.positiveRoots := P.positiveRoots_finite.fintype
  1 + (Finset.univ.sup (fun α : P.positiveRoots => ∑ j, P.simpleRootMultiplicity α j) : ℕ)

theorem chamberFaceDepth_pos : 0 < P.chamberFaceDepth := by
  unfold chamberFaceDepth
  positivity

theorem sum_simpleRootMultiplicity_lt_chamberFaceDepth (α : P.positiveRoots) :
    ∑ j, (P.simpleRootMultiplicity α j : ℝ) < P.chamberFaceDepth := by
  let : Fintype P.positiveRoots := P.positiveRoots_finite.fintype
  have h : (∑ j, P.simpleRootMultiplicity α j) ≤
      Finset.univ.sup (fun β : P.positiveRoots => ∑ j, P.simpleRootMultiplicity β j) :=
    Finset.le_sup (f := fun β : P.positiveRoots => ∑ j, P.simpleRootMultiplicity β j)
      (Finset.mem_univ α)
  have h' := Nat.cast_le (α := ℝ).mpr h
  rw [Nat.cast_sum] at h'
  unfold chamberFaceDepth
  linarith

/-- Logarithmic coordinates deep in the active directions, with the complementary
real parts bounded above. -/
def chamberFaceTube (S : Set J) : Set (J → ℂ) :=
  {z | (∀ j ∈ S, (z j).re < -P.chamberFaceDepth) ∧ (∀ j ∉ S, (z j).re < 1)}

theorem isOpen_chamberFaceTube (S : Set J) : IsOpen (P.chamberFaceTube S) := by
  rw [show P.chamberFaceTube S =
      (⋂ j : S, {z : J → ℂ | (z j).re < -P.chamberFaceDepth}) ∩
      (⋂ j : (Sᶜ : Set J), {z : J → ℂ | (z j).re < 1}) by
      ext z
      simp [chamberFaceTube]]
  exact (isOpen_iInter_of_finite fun j : S =>
    isOpen_lt (Complex.continuous_re.comp (continuous_apply (j : J))) continuous_const).inter
      (isOpen_iInter_of_finite fun j : (Sᶜ : Set J) =>
        isOpen_lt (Complex.continuous_re.comp (continuous_apply (j : J))) continuous_const)

theorem radialRootLogarithm_re_neg_of_mem_chamberFaceTube {S : Set J} {z : J → ℂ}
    (hz : z ∈ P.chamberFaceTube S) (α : P.positiveRoots)
    (hα : ∃ j ∈ S, P.simpleRootMultiplicity α j ≠ 0) :
    (P.radialRootLogarithm α z).re < 0 := by
  classical
  obtain ⟨j, hj, hjα⟩ := hα
  have hjα' : (1 : ℝ) ≤ P.simpleRootMultiplicity α j := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr hjα
  have hzj : (z j).re < -P.chamberFaceDepth := hz.1 j hj
  have hzj' : (z j).re ≤ 0 := hzj.le.trans (neg_nonpos.mpr P.chamberFaceDepth_pos.le)
  have hactive : (P.simpleRootMultiplicity α j : ℝ) * (z j).re < -P.chamberFaceDepth := by
    calc
      (P.simpleRootMultiplicity α j : ℝ) * (z j).re ≤ 1 * (z j).re :=
        mul_le_mul_of_nonpos_right hjα' hzj'
      _ < -P.chamberFaceDepth := by simpa only [one_mul] using hzj
  have hre (i : J) : (z i).re ≤ 1 := by
    by_cases hi : i ∈ S
    · exact (hz.1 i hi).le.trans
        ((neg_nonpos.mpr P.chamberFaceDepth_pos.le).trans zero_le_one)
    · exact (hz.2 i hi).le
  have hrest :
      ∑ i ∈ Finset.univ.erase j, (P.simpleRootMultiplicity α i : ℝ) * (z i).re ≤
        ∑ i, (P.simpleRootMultiplicity α i : ℝ) := by
    calc
      _ ≤ ∑ i ∈ Finset.univ.erase j, (P.simpleRootMultiplicity α i : ℝ) :=
        Finset.sum_le_sum fun i _ => by
          simpa only [mul_one] using mul_le_mul_of_nonneg_left (hre i)
            (Nat.cast_nonneg (α := ℝ) (P.simpleRootMultiplicity α i))
      _ ≤ ∑ i, (P.simpleRootMultiplicity α i : ℝ) := by
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j)]
        exact le_add_of_nonneg_right (Nat.cast_nonneg _)
  rw [P.radialRootLogarithm_re, ← Finset.sum_erase_add _ _ (Finset.mem_univ j)]
  linarith [P.sum_simpleRootMultiplicity_lt_chamberFaceDepth α]

theorem radialRootDenominator_exp_ne_zero_of_re_neg (α : P.positiveRoots) {z : J → ℂ}
    (hz : (P.radialRootLogarithm α z).re < 0) :
    1 - P.radialRootMonomial α (fun j => Complex.exp (z j)) ^ 2 ≠ 0 := by
  have hq : ‖P.radialRootMonomial α (fun j => Complex.exp (z j))‖ < 1 := by
    rw [P.radialRootMonomial_exp, Complex.norm_exp, Real.exp_lt_one_iff]
    exact hz
  intro hzero
  have he := congrArg norm (sub_eq_zero.mp hzero)
  rw [norm_one, norm_pow] at he
  exact (pow_lt_one₀ (norm_nonneg _) hq (by decide : (2 : ℕ) ≠ 0)).ne he.symm

/-- The part of the face tube on which the radial system is regular after exponentiation. -/
def chamberFaceRegularDomain (S : Set J) : Set (J → ℂ) :=
  P.chamberFaceTube S ∩ (fun z j => Complex.exp (z j)) ⁻¹' P.radialRootRegularDomain

theorem isOpen_chamberFaceRegularDomain (S : Set J) :
    IsOpen (P.chamberFaceRegularDomain S) :=
  (P.isOpen_chamberFaceTube S).inter (P.isOpen_radialRootRegularDomain.preimage
    (continuous_pi fun j => Complex.continuous_exp.comp (continuous_apply j)))

theorem mem_chamberFaceRegularDomain_iff {S : Set J} {z : J → ℂ} :
    z ∈ P.chamberFaceRegularDomain S ↔
      z ∈ P.chamberFaceTube S ∧ ∀ α : P.positiveRoots,
        (∀ j ∈ S, P.simpleRootMultiplicity α j = 0) →
          1 - P.radialRootMonomial α (fun j => Complex.exp (z j)) ^ 2 ≠ 0 := by
  classical
  constructor
  · rintro ⟨hz, hreg⟩
    exact ⟨hz, fun α _ => hreg α⟩
  · rintro ⟨hz, hpure⟩
    refine ⟨hz, fun α => ?_⟩
    by_cases hα : ∀ j ∈ S, P.simpleRootMultiplicity α j = 0
    · exact hpure α hα
    · push Not at hα
      exact P.radialRootDenominator_exp_ne_zero_of_re_neg α
        (P.radialRootLogarithm_re_neg_of_mem_chamberFaceTube hz α hα)

theorem mem_chamberFaceRegularDomain_of_eq_on_compl {S : Set J} {z w : J → ℂ}
    (hz : z ∈ P.chamberFaceRegularDomain S) (hw : w ∈ P.chamberFaceTube S)
    (hzw : ∀ j ∉ S, z j = w j) : w ∈ P.chamberFaceRegularDomain S := by
  refine P.mem_chamberFaceRegularDomain_iff.mpr ⟨hw, fun α hα => ?_⟩
  rw [P.radialRootMonomial_exp, ← P.radialRootLogarithm_congr_compl α hα hzw,
    ← P.radialRootMonomial_exp]
  exact hz.2 α

end Langlands.RealReductive.ParabolicPair
