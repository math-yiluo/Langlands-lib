import Langlands.Endoscopy.GenericIntertwining.ArchimedeanBased
import Langlands.Endoscopy.Classical.TitsUnitaryClassificationProof
import Langlands.Representation.NormalizedIntertwining.Archimedean.Basic

/-! # Smooth pinned lifts for types A, B and C -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.ClassicalForm

open Langlands.RealReductive Langlands.Shimura SelfDualBlocks SmoothModel ClassicalTits
open Langlands.Shimura.KottwitzDual
open EvenOrthogonal (Cuts)
open SplitBC (Family cutLabel cutLabel_isSelfDual)
open scoped _root_.Matrix

variable {n : ℕ}

section BC
open BC.Transporter

variable (b : Family) (K : Type*) [RCLike K]

/-- The monomial representative in the symplectic or odd special orthogonal group. -/
def bcTits (a : Signed n) : SplitBC.points b n K := by
  cases b
  · exact ⟨monomial (perm (not_linear .sp) a) (scalar K .symplectic a),
      isometry K .sp a, Subgroup.mem_top _⟩
  · exact ⟨monomial (perm (not_linear .oddSO) a) (scalar K .odd a),
      isometry K .oddSO a, Units.ext (det_odd K a)⟩

variable {b} {a : Signed n} {c d : Cuts n}

theorem bc_based_perm (h : (BC.level b c).Relative (BC.level b d) a) :
    BasedPermutation (fun i => cutLabel b c (idx i)) (fun i => cutLabel b d (idx i))
      (perm (not_linear b) a) := by
  let p := perm (not_linear b) a
  simp only [← lab_eq]
  refine ⟨fun i j => ⟨relative_labels h i j, fun he => ?_⟩, relative_order h⟩
  have he' := relative_labels (relative_inverse h) _ _ he
  change lab b c (p.symm (p i)) = lab b c (p.symm (p j)) at he'
  simpa only [Equiv.symm_apply_apply] using he'

variable [IsModuleTopology ℝ (SplitBC.Mat b n K)]
  (hp : (AlgebraInvolution.ofStar : AlgebraInvolution ℝ (SplitBC.Mat b n K)).IsPositive)

theorem bcTits_based (h : (BC.level b c).Relative (BC.level b d) a) :
    Based (fun x : SplitBC.points b n K => x.val.val)
      (bcStandard b n K hp c).pair.leviSubgroup (bcStandard b n K hp d).pair.leviSubgroup
      (bcTits b K a) := by
  cases b
  · exact based_of_monomial (bc_scalar K _ n hp _ (cutLabel_isSelfDual c))
      (bc_scalar K _ n hp _ (cutLabel_isSelfDual d)) (bc_based_perm h) (g := bcTits _ K a)
      (c := scalar K .symplectic a) rfl
  · exact based_of_monomial (bc_scalar K _ n hp _ (cutLabel_isSelfDual c))
      (bc_scalar K _ n hp _ (cutLabel_isSelfDual d)) (bc_based_perm h) (g := bcTits _ K a)
      (c := scalar K .odd a) rfl

/-- Smooth transport from the rational based torus action on standard B or C Levis. -/
def bcTitsLift (h : (BC.level b c).Relative (BC.level b d) a) :
    WeylLift (bcStandard b n K hp c).pair (bcStandard b n K hp d).pair :=
  WeylLift.ofLevi (bcTits_based K hp h).1

@[simp] theorem bcTitsLift_rep (h : (BC.level b c).Relative (BC.level b d) a) :
    (bcTitsLift K hp h).rep = bcTits b K a := rfl

theorem bcTits_pinned (b : Family) (a : Signed n) :
    Pinned (k := BC.kind b) a (Matrix.of fun i j => (bcTits b K a).val.val (idx i) (idx j)) := by
  apply pinned_of_eq (valid (not_linear b) a)
  cases b
  · exact monomial_eq K .sp a
  · exact monomial_eq K .oddSO a

end BC

section Linear

open NormalizedIntertwining (titsExponent)
open NormalizedIntertwining.Archimedean (titsLift)
open GeneralLinear (permutation permutation_entry)

variable (K : Type) [RCLike K] (p : Equiv.Perm (Fin n))

def linearSigns (i : Fin n) : Kˣ := (-1 : Kˣ) ^ titsExponent p i

theorem linearTits_eq : titsLift K p = monomial p (linearSigns K p) := by
  apply Units.ext
  ext i j
  change ((permutation n K p).val * Matrix.diagonal (fun j => (-1 : K) ^ titsExponent p j)) i j = _
  rw [Matrix.mul_diagonal]
  change permutation n K p i j * _ = _
  rw [permutation_entry, monomial_apply]
  simp [linearSigns, eq_comm]

theorem linearTits_pinned {a : Signed n} (ha : a.valid .linear) :
    Pinned (k := .linear) a (titsLift K a.perm).val := by
  apply pinned_of_eq ha
  rw [linearTits_eq]
  apply Matrix.ext (m := Fin n) (n := Fin n)
  intro i j
  rw [monomial_apply]
  simp [matrix, row, left, coeff, leading, Coord, Kind.dim, j.isLt, ha rfl, crossings,
    titsExponent, linearSigns, eq_comm (a := i)]

variable {p} {l t : Fin n → ℤ}

theorem glReal_based (h : BasedPermutation l t p) :
    Based (fun x : GeneralLinear n ℝ => x.val) (glRealFlag l).pair.leviSubgroup
      (glRealFlag t).pair.leviSubgroup (titsLift ℝ p) :=
  based_of_monomial (glReal_scalar l) (glReal_scalar t) h (g := titsLift ℝ p) (linearTits_eq ℝ p)

theorem glComplex_based (h : BasedPermutation l t p) :
    Based (fun x : GeneralLinear n ℂ => x.val) (glComplexFlag l).pair.leviSubgroup
      (glComplexFlag t).pair.leviSubgroup (titsLift ℂ p) :=
  based_of_monomial (glComplex_scalar l) (glComplex_scalar t) h (g := titsLift ℂ p) (linearTits_eq ℂ p)

def glRealTitsLift (h : BasedPermutation l t p) :
    WeylLift (glRealFlag l).pair (glRealFlag t).pair := WeylLift.ofLevi (glReal_based h).1

def glComplexTitsLift (h : BasedPermutation l t p) :
    WeylLift (glComplexFlag l).pair (glComplexFlag t).pair := WeylLift.ofLevi (glComplex_based h).1

@[simp] theorem glRealTitsLift_rep (h : BasedPermutation l t p) :
    (glRealTitsLift h).rep = titsLift ℝ p := rfl

@[simp] theorem glComplexTitsLift_rep (h : BasedPermutation l t p) :
    (glComplexTitsLift h).rep = titsLift ℂ p := rfl

/-- Inversion counts at opposite coordinates for a reversal-equivariant permutation. -/
theorem exponent_mirror (hr : ∀ i, p i.rev = (p i).rev) (j : Fin n) :
    titsExponent p j.rev + (p j).val = titsExponent p j + j.val := by
  let s := Finset.univ.filter fun k => k < j
  let t := Finset.univ.filter fun k => p k < p j
  have hs : s.card = j.val := by
    rw [← Fin.card_Iio]
    exact Finset.card_equiv (Equiv.refl _) (by simp [s])
  have ht : t.card = (p j).val := by
    rw [← Fin.card_Iio]
    exact Finset.card_equiv p (by simp [t])
  have h₁ : titsExponent p j.rev + (s ∩ t).card = s.card := by
    refine (congrArg₂ (· + ·) ?_ ?_).trans (s.card_filter_add_card_filter_not (fun k => p j < p k))
    · symm
      apply Finset.card_equiv Fin.revPerm
      intro k
      change _ ↔ k.rev ∈ _
      simp [s, hr, Fin.rev_lt_rev]
    · congr 1
      ext k
      simp only [s, t, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
      exact and_congr_right fun hk => ⟨fun h => h.not_gt,
        fun h => lt_of_le_of_ne (le_of_not_gt h) (p.injective.ne hk.ne)⟩
  have h₂ : titsExponent p j + (s ∩ t).card = t.card := by
    refine (congrArg₂ (· + ·) ?_ ?_).trans (t.card_filter_add_card_filter_not (fun k => j < k))
    · simp only [t, titsExponent, Finset.filter_filter, and_comm]
    · congr 1
      ext k
      simp only [s, t, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [and_comm]
      exact and_congr_right fun hk => ⟨fun h => h.not_gt,
        fun h => lt_of_le_of_ne (le_of_not_gt h) (fun e => hk.ne (congrArg p e))⟩
  omega

theorem unitaryTits_mem (hr : ∀ i, p i.rev = (p i).rev) :
    titsLift ℂ p ∈ QuasiSplitUnitary.groupOf Complex.conjAe n := by
  rw [QuasiSplitUnitary.mem_groupOf_iff_conjTranspose Complex.conjAe
    (by ext z; exact star_star z), linearTits_eq]
  let g := monomial p (linearSigns ℂ p)
  change g.valᴴ * (signedAntidiagonalUnit n ℂ).val * g.val = (signedAntidiagonalUnit n ℂ).val
  have hg : g.valᴴ = g.valᵀ := by
    ext i j
    by_cases h : j = p i <;> simp [g, Matrix.conjTranspose_apply, monomial_apply, linearSigns, h]
  rw [hg, signedAnti_monomial]
  apply EvenOrthogonal.MatrixModel.monomial_transpose_mul_monomial _ _ _ _ hr
  intro i
  have e := exponent_mirror hr i.rev
  rw [Fin.rev_rev, hr] at e
  change (linearSigns ℂ p i.rev : ℂ) * linearSigns ℂ p i *
    (((-1 : ℂˣ) ^ (p i).rev.val : ℂˣ) : ℂ) = (((-1 : ℂˣ) ^ i.rev.val : ℂˣ) : ℂ)
  simp only [linearSigns, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]
  rw [mul_assoc, ← pow_add, e, pow_add, ← mul_assoc, ← mul_pow]
  simp

def unitaryTits (hr : ∀ i, p i.rev = (p i).rev) : QuasiSplitUnitary.groupOf Complex.conjAe n :=
  ⟨titsLift ℂ p, unitaryTits_mem hr⟩

theorem unitaryTits_based (hl : IsSelfDual l) (ht : IsSelfDual t)
    (hr : ∀ i, p i.rev = (p i).rev) (h : BasedPermutation l t p) :
    Based (fun x : QuasiSplitUnitary.groupOf Complex.conjAe n => x.val.val)
      (unitaryFlag l hl).pair.leviSubgroup (unitaryFlag t ht).pair.leviSubgroup (unitaryTits hr) :=
  based_of_monomial (unitary_scalar l hl) (unitary_scalar t ht) h (g := unitaryTits hr)
    (linearTits_eq ℂ p)

def unitaryTitsLift (hl : IsSelfDual l) (ht : IsSelfDual t)
    (hr : ∀ i, p i.rev = (p i).rev) (h : BasedPermutation l t p) :
    WeylLift (unitaryFlag l hl).pair (unitaryFlag t ht).pair :=
  WeylLift.ofLevi (unitaryTits_based hl ht hr h).1

variable {b : Family} {c d : Cuts n} {a : Signed (SplitBC.size b n)}

def unitaryStandardLift (h : (ClassicalTits.Unitary.level b c).Relative
    (ClassicalTits.Unitary.level b d) a) :
    WeylLift (unitaryStandard b c).pair (unitaryStandard b d).pair :=
  unitaryTitsLift (cutLabel_isSelfDual c) (cutLabel_isSelfDual d)
    (ClassicalTits.Unitary.relative_rev h)
    ⟨ClassicalTits.Unitary.relative_labels h, ClassicalTits.Unitary.Transporter.relative_order h⟩

theorem unitaryStandardLift_pinned (h : (ClassicalTits.Unitary.level b c).Relative
    (ClassicalTits.Unitary.level b d) a) :
    Pinned (k := .linear) a (unitaryStandardLift h).rep.val.val :=
  linearTits_pinned ℂ h.1

end Linear
end Langlands.Endoscopy.GenericIntertwining.ClassicalForm
