import Langlands.Shimura.Unitary.HarrisUnitaryLieRealForm
import Langlands.Shimura.Unitary.HarrisUnitaryPair
import Langlands.Shimura.Unitary.ComplexMatrixInvolution

/-!
# The Casimir element of the norm-one Harris Lie algebra

For a Lie action `π` of `𝔤 = ∏_{i ∈ I} 𝔤𝔩_n(ℂ)` (`HarrisUnitaryLieAlgebra n I`) on a complex
vector space, the Casimir operator of the trace form is
`Ω = ∑_i ∑_{a,b} π(E^i_{ab}) π(E^i_{ba})` (`harrisUnitaryCasimir`), where `E^i_{ab}` is the
matrix unit in the factor `i` (`harrisUnitaryMatrixUnit`). This file proves:

* `harrisUnitaryCasimir_conj`: `∑ π(u E^i_{ab} u⁻¹) π(u E^i_{ba} u⁻¹) = Ω` for every unit `u`,
  so `Ω` commutes with every operator that intertwines `π` with `π ∘ Ad(g)`;
* `harrisUnitaryLieInvolution_matrixUnit`: the involution `σ` defining the real form maps
  `E^i_{ab}` to `ε^i_a ε^i_b E^i_{ba}`, where `ε^i_a = ±1` are the signature signs
  (`harrisUnitarySign`);
* `span_harrisUnitarySquareFamily` and `sum_sq_harrisUnitarySquareFamily`: the real parts of
  `E^i_{ab}` and `i E^i_{ab}` span the real Lie algebra, and the sum of the squares of their
  actions is `Ω - ∑ (1 + ε^i_a ε^i_b) π(E^i_{ab}) π(E^i_{ba})`;
* `harrisUnitaryMatrixUnit_mem_compactLie`: `E^i_{ab}` lies in the complexified compact Lie
  algebra when `1 + ε^i_a ε^i_b ≠ 0`.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.Shimura

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ} {I : Type} [Fintype I] [DecidableEq I]

local notation "𝔤¹" => HarrisUnitaryLieAlgebra n I

variable (n I) in
/-- The matrix unit `E^i_{ab}` of `∏_{i ∈ I} 𝔤𝔩_n(ℂ)`: the matrix unit `E_{ab}` in the factor
`i` and zero in the other factors. -/
def harrisUnitaryMatrixUnit (i : I) (a b : Fin n) : HarrisUnitaryLieAlgebra n I :=
  HarrisUnitaryLieAlgebra.mk (Pi.single i (Matrix.single a b 1))

local notation "E" => harrisUnitaryMatrixUnit n I

/-! ## Entries -/

/-- The entry `(j, r, s)` as a linear functional. -/
private def entry (j : I) (r s : Fin n) : 𝔤¹ →ₗ[ℂ] ℂ where
  toFun X := X.matrices j r s
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fintype I] [DecidableEq I] in
private theorem entry_apply (j : I) (r s : Fin n) (X : 𝔤¹) : entry j r s X = X.matrices j r s :=
  rfl

omit [Fintype I] [DecidableEq I] in
private theorem ext_entry {X Y : 𝔤¹} (h : ∀ j r s, entry j r s X = entry j r s Y) : X = Y := by
  apply HarrisUnitaryLieAlgebra.ext
  funext j
  ext r s
  exact h j r s

omit [Fintype I] [DecidableEq I] in
private theorem entry_mul (j : I) (r s : Fin n) (X Y : 𝔤¹) :
    entry j r s (X * Y) = ∑ t, X.matrices j r t * Y.matrices j t s := by
  rw [entry_apply, HarrisUnitaryLieAlgebra.matrices_mul, Pi.mul_apply, Matrix.mul_apply]

omit [Fintype I] in
@[simp]
theorem matrices_harrisUnitaryMatrixUnit (i : I) (a b : Fin n) (j : I) (p q : Fin n) :
    (E i a b).matrices j p q = if j = i ∧ a = p ∧ b = q then 1 else 0 := by
  by_cases hj : j = i
  · subst hj
    simp [harrisUnitaryMatrixUnit, Matrix.single_apply]
  · simp [harrisUnitaryMatrixUnit, hj]

/-- Every element is the combination of the matrix units with its entries. -/
theorem harrisUnitaryLieAlgebra_eq_sum (X : 𝔤¹) :
    X = ∑ i, ∑ a, ∑ b, X.matrices i a b • E i a b := by
  refine ext_entry fun j r s => ?_
  simp only [map_sum, map_smul, entry_apply, matrices_harrisUnitaryMatrixUnit, smul_eq_mul,
    mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single j (fun i _ hi => by simp [Ne.symm hi]) (by simp)]
  rw [Finset.sum_eq_single r (fun a _ ha => by simp [ha]) (by simp)]
  rw [Finset.sum_eq_single s (fun b _ hb => by simp [hb]) (by simp)]
  simp

omit [Fintype I] in
theorem mul_harrisUnitaryMatrixUnit (X : 𝔤¹) (i : I) (a b : Fin n) :
    X * E i a b = ∑ p, X.matrices i p a • E i p b := by
  refine ext_entry fun j r s => ?_
  rw [entry_mul]
  simp only [map_sum, map_smul, entry_apply, matrices_harrisUnitaryMatrixUnit, smul_eq_mul,
    mul_ite, mul_one, mul_zero]
  by_cases hj : j = i
  · subst hj
    rw [Finset.sum_eq_single a (fun t _ ht => by simp [Ne.symm ht]) (by simp)]
    rw [Finset.sum_eq_single r (fun p _ hp => by simp [hp]) (by simp)]
    simp
  · simp [hj]

omit [Fintype I] in
theorem harrisUnitaryMatrixUnit_mul (X : 𝔤¹) (i : I) (a b : Fin n) :
    E i a b * X = ∑ s, X.matrices i b s • E i a s := by
  refine ext_entry fun j r s => ?_
  rw [entry_mul]
  simp only [map_sum, map_smul, entry_apply, matrices_harrisUnitaryMatrixUnit, smul_eq_mul,
    ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero]
  by_cases hj : j = i
  · subst hj
    rw [Finset.sum_eq_single b (fun t _ ht => by simp [Ne.symm ht]) (by simp)]
    rw [Finset.sum_eq_single s (fun p _ hp => by simp [hp]) (by simp)]
    simp
  · simp [hj]

/-! ## The Casimir operator and its invariance -/

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- The Casimir operator `Ω = ∑_i ∑_{a,b} π(E^i_{ab}) π(E^i_{ba})` of the trace form of
`∏_{i ∈ I} 𝔤𝔩_n(ℂ)`. -/
def harrisUnitaryCasimir (π : 𝔤¹ →ₗ⁅ℂ⁆ Module.End ℂ V) : Module.End ℂ V :=
  ∑ i, ∑ a, ∑ b, π (E i a b) * π (E i b a)

private theorem sum_smul_reorder {α β γ δ N : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [Fintype δ] [AddCommGroup N] [Module ℂ N] (c : α → γ → δ → ℂ) (F : β → γ → δ → N) :
    ∑ a, ∑ b, ∑ g, ∑ h, c a g h • F b g h = ∑ b, ∑ g, ∑ h, (∑ a, c a g h) • F b g h := by
  calc ∑ a, ∑ b, ∑ g, ∑ h, c a g h • F b g h
      = ∑ b, ∑ a, ∑ g, ∑ h, c a g h • F b g h := Finset.sum_comm
    _ = ∑ b, ∑ g, ∑ a, ∑ h, c a g h • F b g h :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ b, ∑ g, ∑ h, ∑ a, c a g h • F b g h :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ b, ∑ g, ∑ h, (∑ a, c a g h) • F b g h := by
        simp only [Finset.sum_smul]

/-- **Invariance of the Casimir tensor.** For every bilinear map `B` and every unit `u`,
`∑ B(u E^i_{ab} u⁻¹, u E^i_{ba} u⁻¹) = ∑ B(E^i_{ab}, E^i_{ba})`. -/
theorem sum_bilinear_conj_harrisUnitaryMatrixUnit {N : Type*} [AddCommGroup N] [Module ℂ N]
    (B : 𝔤¹ →ₗ[ℂ] 𝔤¹ →ₗ[ℂ] N) (u : (𝔤¹)ˣ) :
    ∑ i, ∑ a, ∑ b, B ((u : 𝔤¹) * E i a b * ((u⁻¹ : (𝔤¹)ˣ) : 𝔤¹))
        ((u : 𝔤¹) * E i b a * ((u⁻¹ : (𝔤¹)ˣ) : 𝔤¹)) =
      ∑ i, ∑ a, ∑ b, B (E i a b) (E i b a) := by
  refine Finset.sum_congr rfl fun i _ => ?_
  set P := (u : 𝔤¹).matrices i
  set Q := ((u⁻¹ : (𝔤¹)ˣ) : 𝔤¹).matrices i
  have hPQ : ∀ p s, ∑ a, P p a * Q a s = if p = s then 1 else 0 := by
    intro p s
    have h := congrArg (entry i p s) (u.mul_inv)
    rw [entry_mul] at h
    rw [h, entry_apply]
    change (1 : I → Matrix (Fin n) (Fin n) ℂ) i p s = _
    rw [Pi.one_apply, Matrix.one_apply]
  -- first stage: expand the outer factors
  have h1 : ∀ a b, B ((u : 𝔤¹) * E i a b * ((u⁻¹ : (𝔤¹)ˣ) : 𝔤¹))
      ((u : 𝔤¹) * E i b a * ((u⁻¹ : (𝔤¹)ˣ) : 𝔤¹)) =
      ∑ p, ∑ s, (P p a * Q a s) •
        B (E i p b * ((u⁻¹ : (𝔤¹)ˣ) : 𝔤¹)) ((u : 𝔤¹) * E i b s) := by
    intro a b
    rw [mul_harrisUnitaryMatrixUnit, mul_assoc, harrisUnitaryMatrixUnit_mul, Finset.sum_mul,
      Finset.mul_sum]
    simp only [smul_mul_assoc, mul_smul_comm, map_sum, map_smul, LinearMap.sum_apply,
      LinearMap.smul_apply, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun s _ => by rw [mul_comm]
  simp only [h1]
  rw [sum_smul_reorder (fun a p s => P p a * Q a s)
    (fun b p s => B (E i p b * ((u⁻¹ : (𝔤¹)ˣ) : 𝔤¹)) ((u : 𝔤¹) * E i b s))]
  simp only [hPQ, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  -- second stage: expand the inner factors
  have h2 : ∀ b p, B (E i p b * ((u⁻¹ : (𝔤¹)ˣ) : 𝔤¹)) ((u : 𝔤¹) * E i b p) =
      ∑ q, ∑ r, (Q b q * P r b) • B (E i p q) (E i r p) := by
    intro b p
    rw [mul_harrisUnitaryMatrixUnit, harrisUnitaryMatrixUnit_mul]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
      Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun r _ => by rw [mul_comm]
  simp only [h2]
  rw [sum_smul_reorder (fun b q r => Q b q * P r b) (fun p q r => B (E i p q) (E i r p))]
  have hQP : ∀ q r, ∑ b, Q b q * P r b = if r = q then 1 else 0 := by
    intro q r
    rw [← hPQ r q]
    exact Finset.sum_congr rfl fun b _ => mul_comm _ _
  simp only [hQP, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- The Casimir operator is invariant under conjugation of its matrix units. -/
theorem harrisUnitaryCasimir_conj (π : 𝔤¹ →ₗ⁅ℂ⁆ Module.End ℂ V) (u : (𝔤¹)ˣ) :
    ∑ i, ∑ a, ∑ b, π ((u : 𝔤¹) * E i a b * ((u⁻¹ : (𝔤¹)ˣ) : 𝔤¹)) *
        π ((u : 𝔤¹) * E i b a * ((u⁻¹ : (𝔤¹)ˣ) : 𝔤¹)) = harrisUnitaryCasimir π :=
  sum_bilinear_conj_harrisUnitaryMatrixUnit
    ((LinearMap.mul ℂ (Module.End ℂ V)).compl₁₂ π.toLinearMap π.toLinearMap) u

/-- An operator `R` with `R π(X) = π(Ad(g) X) R` commutes with the Casimir operator. -/
theorem harrisUnitaryCasimir_comm {d : I} (π : 𝔤¹ →ₗ⁅ℂ⁆ Module.End ℂ V)
    (g : HarrisUnitaryGroup n I d) (R : Module.End ℂ V)
    (hR : ∀ X, R * π X = π (HarrisUnitaryGroup.adjoint n I d g X) * R) :
    R * harrisUnitaryCasimir π = harrisUnitaryCasimir π * R := by
  conv_rhs => rw [← harrisUnitaryCasimir_conj π g.1]
  simp only [harrisUnitaryCasimir, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ =>
    Finset.sum_congr rfl fun b _ => ?_
  rw [← mul_assoc, hR, mul_assoc, hR, ← mul_assoc]
  rfl

/-! ## The involution of the real form on matrix units -/

variable (d : I)

variable (n) in
/-- The signature sign `ε^i_a`: `-1` for the last index of the distinguished factor, `1`
otherwise. The involution `σ` is `X ↦ J X* J` with `J = diag(ε^i_a)` in each factor. -/
def harrisUnitarySign (i : I) (a : Fin n) : ℂ :=
  if a.val < (if i = d then n - 1 else n) then 1 else -1

omit [Fintype I] in
theorem harrisUnitarySign_mul_self (i : I) (a : Fin n) :
    harrisUnitarySign n d i a * harrisUnitarySign n d i a = 1 := by
  unfold harrisUnitarySign
  split_ifs <;> norm_num

omit [Fintype I] in
theorem star_harrisUnitarySign (i : I) (a : Fin n) :
    star (harrisUnitarySign n d i a) = harrisUnitarySign n d i a := by
  unfold harrisUnitarySign
  split_ifs <;> simp

/-- The involution `σ` of `∏_{i ∈ I} M_n(ℂ)` (`harrisArchimedeanInvolution`), viewed on the
complexified Lie algebra. Its real form `{X | X + σ X = 0}` is `harrisUnitaryRealForm`. -/
def harrisUnitaryLieInvolution (X : 𝔤¹) : 𝔤¹ :=
  HarrisUnitaryLieAlgebra.mk (harrisArchimedeanInvolution n I d X.matrices)

omit [Fintype I] in
theorem matrices_harrisUnitaryLieInvolution (X : 𝔤¹) (j : I) (p q : Fin n) :
    (harrisUnitaryLieInvolution d X).matrices j p q =
      harrisUnitarySign n d j p * star (X.matrices j q p) * harrisUnitarySign n d j q := by
  change signatureAdjoint n (if j = d then n - 1 else n) (X.matrices j) p q = _
  rw [ComplexMatrix.signatureAdjoint_entry]
  rfl

omit [Fintype I] in
theorem harrisUnitaryLieInvolution_add (X Y : 𝔤¹) :
    harrisUnitaryLieInvolution d (X + Y) =
      harrisUnitaryLieInvolution d X + harrisUnitaryLieInvolution d Y := by
  refine ext_entry fun j r s => ?_
  simp only [map_add, entry_apply, matrices_harrisUnitaryLieInvolution,
    HarrisUnitaryLieAlgebra.matrices_add, Pi.add_apply, Matrix.add_apply, star_add]
  ring

omit [Fintype I] in
theorem harrisUnitaryLieInvolution_smul (c : ℂ) (X : 𝔤¹) :
    harrisUnitaryLieInvolution d (c • X) = star c • harrisUnitaryLieInvolution d X := by
  refine ext_entry fun j r s => ?_
  simp only [map_smul, entry_apply, matrices_harrisUnitaryLieInvolution,
    HarrisUnitaryLieAlgebra.matrices_smul, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul,
    star_mul']
  ring

omit [Fintype I] in
theorem harrisUnitaryLieInvolution_zero : harrisUnitaryLieInvolution d (0 : 𝔤¹) = 0 := by
  simpa using harrisUnitaryLieInvolution_smul d 0 (0 : 𝔤¹)

omit [Fintype I] in
theorem harrisUnitaryLieInvolution_matrixUnit (i : I) (a b : Fin n) :
    harrisUnitaryLieInvolution d (E i a b) =
      (harrisUnitarySign n d i a * harrisUnitarySign n d i b) • E i b a := by
  refine ext_entry fun j r s => ?_
  simp only [map_smul, entry_apply, matrices_harrisUnitaryLieInvolution,
    matrices_harrisUnitaryMatrixUnit, smul_eq_mul]
  by_cases h : j = i ∧ a = s ∧ b = r
  · obtain ⟨rfl, rfl, rfl⟩ := h
    simp only [and_self, ite_true, star_one, mul_one]
    ring
  · have h' : ¬(j = i ∧ b = r ∧ a = s) := fun h' => h ⟨h'.1, h'.2.2, h'.2.1⟩
    simp [h, h']

omit [Fintype I] in
theorem mem_harrisUnitaryRealForm_iff (X : 𝔤¹) :
    X ∈ harrisUnitaryRealForm n I d ↔ harrisUnitaryLieInvolution d X = -X := by
  change X.matrices + harrisArchimedeanInvolution n I d X.matrices = 0 ↔
    HarrisUnitaryLieAlgebra.mk (harrisArchimedeanInvolution n I d X.matrices) = -X
  constructor
  · intro h
    exact eq_neg_of_add_eq_zero_right h
  · intro h
    have h' : harrisArchimedeanInvolution n I d X.matrices = -X.matrices := h
    rw [h', add_neg_cancel]

/-! ## A real spanning family and its sum of squares -/

local notation "Sℝ" => HarrisUnitaryLieModel n I d

theorem harrisUnitaryLieModelInclusion_realPart (X : 𝔤¹) :
    harrisUnitaryLieModelInclusion n I d (harrisUnitaryLieRealPart n I d X) =
      (2⁻¹ : ℂ) • (X - harrisUnitaryLieInvolution d X) := by
  apply HarrisUnitaryLieAlgebra.ext
  rw [matrices_harrisUnitaryLieModelInclusion, coe_harrisUnitaryLieRealPart,
    HarrisUnitaryLieAlgebra.matrices_smul]
  funext j
  ext r s
  simp only [Pi.smul_apply, Matrix.smul_apply, Pi.sub_apply, Matrix.sub_apply, smul_eq_mul]
  rw [Complex.real_smul]
  push_cast
  rfl

variable (n I) in
/-- The real parts of the matrix units `E^i_{ab}` (`false`) and of `i E^i_{ab}` (`true`). -/
def harrisUnitarySquareFamily (k : I × Fin n × Fin n × Bool) : HarrisUnitaryLieModel n I d :=
  harrisUnitaryLieRealPart n I d
    (if k.2.2.2 then Complex.I • E k.1 k.2.1 k.2.2.1 else E k.1 k.2.1 k.2.2.1)

/-- The family `harrisUnitarySquareFamily` spans the real Lie model. -/
theorem span_harrisUnitarySquareFamily :
    Submodule.span ℝ (Set.range (harrisUnitarySquareFamily n I d)) = ⊤ := by
  rw [eq_top_iff]
  intro Y _
  rw [← harrisUnitaryLieRealPart_inclusion (n := n) (I := I) (d := d) Y,
    harrisUnitaryLieAlgebra_eq_sum (harrisUnitaryLieModelInclusion n I d Y), map_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [map_sum]
  refine Submodule.sum_mem _ fun a _ => ?_
  rw [map_sum]
  refine Submodule.sum_mem _ fun b _ => ?_
  set c := (harrisUnitaryLieModelInclusion n I d Y).matrices i a b
  have hc : c • E i a b = c.re • E i a b + c.im • (Complex.I • E i a b) := by
    rw [← Complex.coe_smul, ← Complex.coe_smul, smul_smul, ← add_smul]
    congr 1
    exact (Complex.re_add_im c).symm
  rw [hc, map_add, map_smul, map_smul]
  refine Submodule.add_mem _ (Submodule.smul_mem _ _ ?_) (Submodule.smul_mem _ _ ?_)
  · exact Submodule.subset_span ⟨(i, a, b, false), rfl⟩
  · exact Submodule.subset_span ⟨(i, a, b, true), rfl⟩

private theorem square_pair (s : ℂ) (A B : Module.End ℂ V) :
    ((2⁻¹ : ℂ) • (A - s • B)) ^ 2 + ((2⁻¹ : ℂ) • (Complex.I • A + Complex.I • s • B)) ^ 2 =
      (-(2⁻¹ : ℂ) * s) • (A * B + B * A) := by
  have hI : Complex.I • A + Complex.I • s • B = Complex.I • (A + s • B) := by
    rw [smul_add]
  rw [hI, smul_pow, smul_pow, smul_pow, Complex.I_sq]
  simp only [sq, add_mul, mul_add, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_smul]
  module

/-- **Sum of squares.** The squares of the actions of the real spanning family add up to the
Casimir operator minus `∑ (1 + ε^i_a ε^i_b) π(E^i_{ab}) π(E^i_{ba})`. -/
theorem sum_sq_harrisUnitarySquareFamily (π : 𝔤¹ →ₗ⁅ℂ⁆ Module.End ℂ V) :
    ∑ k, π (harrisUnitaryLieModelInclusion n I d (harrisUnitarySquareFamily n I d k)) ^ 2 =
      harrisUnitaryCasimir π - ∑ i, ∑ a, ∑ b,
        (1 + harrisUnitarySign n d i a * harrisUnitarySign n d i b) •
          (π (E i a b) * π (E i b a)) := by
  have hterm : ∀ i a b,
      π (harrisUnitaryLieModelInclusion n I d
          (harrisUnitarySquareFamily n I d (i, a, b, false))) ^ 2 +
        π (harrisUnitaryLieModelInclusion n I d
          (harrisUnitarySquareFamily n I d (i, a, b, true))) ^ 2 =
      (-(2⁻¹ : ℂ) * (harrisUnitarySign n d i a * harrisUnitarySign n d i b)) •
        (π (E i a b) * π (E i b a) + π (E i b a) * π (E i a b)) := by
    intro i a b
    simp only [harrisUnitarySquareFamily, Bool.false_eq_true, ite_false, ite_true,
      harrisUnitaryLieModelInclusion_realPart, harrisUnitaryLieInvolution_smul,
      harrisUnitaryLieInvolution_matrixUnit, map_smul, map_sub, map_add, Complex.star_def,
      Complex.conj_I, neg_smul, sub_neg_eq_add]
    exact square_pair _ _ _
  have hsplit :
      ∑ k, π (harrisUnitaryLieModelInclusion n I d (harrisUnitarySquareFamily n I d k)) ^ 2 =
        ∑ i, ∑ a, ∑ b,
          (-(2⁻¹ : ℂ) * (harrisUnitarySign n d i a * harrisUnitarySign n d i b)) •
            (π (E i a b) * π (E i b a) + π (E i b a) * π (E i a b)) := by
    simp only [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ =>
      Finset.sum_congr rfl fun b _ => ?_
    rw [Fintype.sum_bool, add_comm]
    exact hterm i a b
  have hswap : ∀ i, ∑ a, ∑ b,
      (-(2⁻¹ : ℂ) * (harrisUnitarySign n d i a * harrisUnitarySign n d i b)) •
        (π (E i b a) * π (E i a b)) =
      ∑ a, ∑ b, (-(2⁻¹ : ℂ) * (harrisUnitarySign n d i a * harrisUnitarySign n d i b)) •
        (π (E i a b) * π (E i b a)) := by
    intro i
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [mul_comm (harrisUnitarySign n d i b)]
  rw [hsplit, harrisUnitaryCasimir, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [smul_add, Finset.sum_add_distrib]
  rw [hswap i, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  module

/-! ## Compact matrix units -/

omit [Fintype I] in
/-- `E^i_{ab}` lies in the complexified compact Lie algebra when `ε^i_a ε^i_b ≠ -1`. -/
theorem harrisUnitaryMatrixUnit_mem_compactLie (i : I) (a b : Fin n)
    (h : 1 + harrisUnitarySign n d i a * harrisUnitarySign n d i b ≠ 0) :
    E i a b ∈ harrisUnitaryCompactLie n I d := by
  change (E i a b).matrices d * signatureMatrix n (n - 1) =
    signatureMatrix n (n - 1) * (E i a b).matrices d
  ext p q
  simp only [signatureMatrix, Matrix.mul_diagonal, Matrix.diagonal_mul,
    matrices_harrisUnitaryMatrixUnit]
  by_cases hp : d = i ∧ a = p ∧ b = q
  · obtain ⟨rfl, rfl, rfl⟩ := hp
    simp only [and_self, ite_true, one_mul, mul_one]
    unfold harrisUnitarySign at h
    simp only [ite_true] at h
    split_ifs at h ⊢ <;> first | (norm_num at h; done) | norm_num
  · simp [hp]

end Langlands.Shimura
