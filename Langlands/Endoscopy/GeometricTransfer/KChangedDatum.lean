import Langlands.Endoscopy.GeometricTransfer.KMatrixVariation
import Langlands.Endoscopy.GeometricTransfer.KSectionDatum
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.FieldTheory.Perfect

/-! # Endoscopic data from angular changes of a normalizing section -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
namespace Langlands.Endoscopy.GeometricTransfer.RealPhase
open Langlands.Weil.Archimedean SimultaneousTransfer Parameter Data

section Semisimple
open _root_.Polynomial

private theorem semisimple_of_power {V : Type} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    {f : Module.End ℂ V} (hu : IsUnit f) {n : ℕ} (hn : 0 < n)
    (h : (f ^ n).IsSemisimple) : f.IsSemisimple := by
  let p := minpoly ℂ (f ^ n)
  have hsep : IsCoprime p (derivative p) :=
    PerfectField.separable_iff_squarefree.mpr h.minpoly_squarefree
  have hX : IsCoprime p X := by
    apply IsCoprime.symm
    apply irreducible_X.coprime_iff_not_dvd.mpr
    rintro ⟨q, hq⟩
    have hp : p ≠ 0 := h.minpoly_squarefree.ne_zero
    have hne : q ≠ 0 := by rintro rfl; simp [hq] at hp
    have hz : aeval (f ^ n) p = 0 := minpoly.aeval _ _
    rw [hq, map_mul, aeval_X] at hz
    have h0 : aeval (f ^ n) q = 0 := (hu.pow n).mul_left_cancel (hz.trans (mul_zero _).symm)
    have hle := natDegree_le_of_dvd (minpoly.dvd ℂ (f ^ n) h0) hne
    change p.natDegree ≤ q.natDegree at hle
    rw [hq, natDegree_mul X_ne_zero hne, natDegree_X] at hle
    omega
  have hX' := hX.map (expand ℂ n).toRingHom
  change IsCoprime (expand ℂ n p) (expand ℂ n X) at hX'
  rw [expand_X, IsCoprime.pow_right_iff hn] at hX'
  have hunit : IsUnit (n : ℂ[X]) := by
    rw [← C_eq_natCast]
    exact (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hn.ne')).map C
  have he : (expand ℂ n p).Separable := by
    rw [separable_def, derivative_expand]
    refine (hsep.map (expand ℂ n).toRingHom).mul_right ?_
    rw [isCoprime_mul_unit_left_right hunit]
    exact hX'.pow_right
  apply Module.End.isSemisimple_of_squarefree_aeval_eq_zero he.squarefree
  rw [expand_aeval]
  exact minpoly.aeval _ _

theorem semisimple_of_equal_powers {r : ℕ} (x y : ComplexGL r) {n : ℕ} (hn : 0 < n)
    (he : x ^ n = y ^ n) (hy : Module.End.IsSemisimple (Matrix.toLin' y.val)) :
    Module.End.IsSemisimple (Matrix.toLin' x.val) := by
  have hu : IsUnit (Matrix.toLin' x.val) := by
    refine ⟨⟨_, Matrix.toLin' x⁻¹.val, ?_, ?_⟩, rfl⟩
    · change (Matrix.toLin' x.val).comp (Matrix.toLin' x⁻¹.val) = 1
      rw [← Matrix.toLin'_mul, Units.mul_inv, Matrix.toLin'_one]
      rfl
    · change (Matrix.toLin' x⁻¹.val).comp (Matrix.toLin' x.val) = 1
      rw [← Matrix.toLin'_mul, Units.inv_mul, Matrix.toLin'_one]
      rfl
  apply semisimple_of_power hu hn
  rw [← Matrix.toLin'_pow, ← Units.val_pow_eq_pow_val, he, Units.val_pow_eq_pow_val, Matrix.toLin'_pow]
  exact hy.pow n

end Semisimple

local notation "Γ" => GaloisSide ℝ
variable {A B M : Type} [CommGroup A] [MulDistribMulAction Γ A]
  [CommGroup B] [CommGroup M] {D : Coordinates conjugation A B}
  {P : Presentation D M} {L : TwistedMatrixLGroup RealWeil} {a : RealWeil → ComplexGL L.n}
  {E : EndoscopicDatum L a}

namespace NormalizingSection
variable {C : Characters M} (S : NormalizingSection E C)

private theorem finite_signs [Module.Finite ℤ (Additive M)] : Finite (minusOne (M := M)).range := by
  let : Group.FG M := GroupFG.iff_add_fg.mpr (Module.Finite.iff_addGroup_fg.mp inferInstance)
  let : Group.FG (minusOne (M := M)).range := Group.fg_of_surjective minusOne.rangeRestrict_surjective
  apply CommGroup.finite_of_fg_isMulTorsion
  rintro ⟨x, t, rfl⟩
  apply isOfFinOrder_iff_pow_eq_one.mpr
  refine ⟨2, by decide, Subtype.ext ?_⟩
  change minusOne t ^ 2 = 1
  have h : (minusOne t)⁻¹ = minusOne t := (map_inv minusOne t).symm.trans (minusOne_inv _)
  rw [pow_two]
  exact (congrArg (· * minusOne t) h.symm).trans (inv_mul_cancel (minusOne t))

private theorem sign_powers (t : M) (n : ℕ) :
    ∃ z : (minusOne (M := M)).range, S.element t ^ n = S.torus z.val * E.s ^ n := by
  induction n with
  | zero => exact ⟨1, by simp⟩
  | succ n ih =>
    obtain ⟨⟨z, u, rfl⟩, he⟩ := ih
    refine ⟨minusOne.rangeRestrict (t * S.θ u), ?_⟩
    change S.element t ^ (n + 1) = S.torus (minusOne (t * S.θ u)) * E.s ^ (n + 1)
    change S.element t ^ n = S.torus (minusOne u) * E.s ^ n at he
    rw [pow_succ', he, element, map_mul minusOne, map_mul S.torus, pow_succ', mul_assoc,
      ← mul_assoc E.s, S.twist]
    simp only [mul_assoc]
    rfl

variable [Module.Finite ℤ (Additive M)]

theorem common_power (t : M) : ∃ n : ℕ, 0 < n ∧ S.element t ^ n = E.s ^ n := by
  let : Finite (minusOne (M := M)).range := finite_signs
  choose z hz using S.sign_powers t
  obtain ⟨i, j, hn, he⟩ := Finite.exists_ne_map_eq_of_infinite z
  wlog hij : i < j generalizing i j
  · exact this j i (Ne.symm hn) he.symm (by omega)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij.le
  refine ⟨k, by omega, ?_⟩
  have h := hz (i + k)
  rw [pow_add, hz i, he, pow_add, ← mul_assoc] at h
  exact mul_left_cancel h

theorem element_semisimple (t : M) : Module.End.IsSemisimple (Matrix.toLin' (S.element t).val) := by
  obtain ⟨n, hn, h⟩ := S.common_power t
  exact semisimple_of_equal_powers _ _ hn h E.semisimple

variable (U : NormalizingSection E P.source) (X : P.Difference)
  (ha : ∀ l, (X.q l).val = l / U.θ l) (d : D.anti) (t : M) (ht : P.r t = d.val)

def variedSection (ha : ∀ l, (X.q l).val = l / U.θ l) (ht : P.r t = d.val) : MatrixSection L a where
  c := U.modify (X.exponent d t ht)
  continuous := U.continuous_modify _
  mem := U.modify_mem _
  s := U.element t
  s_mem := U.element_mem _
  cocycle := E.cocycle
  isCocycle := E.isCocycle
  cohomologous := E.cohomologous
  conj := U.variation_conj X ha d t ht

/-- The datum with corrected splitting and twisted element, for the original central cocycle. -/
def variedDatum (ha : ∀ l, (X.q l).val = l / U.θ l) (ht : P.r t = d.val) : EndoscopicDatum L a :=
  (U.variedSection X d t ha ht).datum (U.element_semisimple t)

def variedNormalizingSection (ha : ∀ l, (X.q l).val = l / U.θ l) (ht : P.r t = d.val) :
    NormalizingSection (U.variedDatum X d t ha ht) P.source where
  torus := U.torus
  continuous := U.continuous
  dual := U.dual
  c := U.modify (X.exponent d t ht)
  continuous_c := U.continuous_modify _
  mem := (U.variedSection X d t ha ht).section_mem
  action := U.modify_action _
  θ := U.θ
  twist := U.element_action _

end NormalizingSection
end Langlands.Endoscopy.GeometricTransfer.RealPhase
