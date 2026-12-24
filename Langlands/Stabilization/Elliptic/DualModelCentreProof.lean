import Langlands.Stabilization.Elliptic.DualModelCentre
import Langlands.Stabilization.Elliptic.RegularTransferReduction
import Langlands.GroupScheme.Torus.SplitSubtorusRetract
import Langlands.Geometry.Manifold.LinearLieGroup.CompactMaximalTorus
import Langlands.Endoscopy.Data.StandardOutKernel.EllipticCompact
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.GroupTheory.Divisible

/-! # The central ambiguity in lifting a character of the simply connected torus -/

noncomputable section

namespace Langlands.Stabilization.Elliptic

open _root_.AlgebraicGeometry GroupScheme GroupScheme.AlgebraicFundamentalGroup Endoscopy.Generic
open Endoscopy.Parameter Multiplicative LinearLieGroup NormedSpace
open scoped Matrix.Norms.Operator

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

namespace DualModelCentre

variable {Y : Type} [AddCommGroup Y] [Module.Free ℤ Y]

private theorem coord {x : Y} (hx : x ≠ 0) : ∃ f : Y →ₗ[ℤ] ℤ, f x ≠ 0 := by
  by_contra! h
  exact hx ((Module.forall_dual_apply_eq_zero_iff ℤ x).mp h)

private theorem evaluate {x : Y} (hx : x ≠ 0) (u : ℂˣ) :
    ∃ z : Multiplicative Y →* ℂˣ, z (ofAdd x) = u := by
  obtain ⟨f, hf⟩ := coord hx
  let : RootableBy ℂˣ ℕ := rootableByOfPowLeftSurj _ _ fun {n} hn a => by
    obtain ⟨v, hv⟩ := IsAlgClosed.exists_pow_nat_eq (a : ℂ) (Nat.pos_of_ne_zero hn)
    have hv0 : v ≠ 0 := by
      rintro rfl
      exact a.ne_zero (hv.symm.trans (zero_pow hn))
    exact ⟨Units.mk0 v hv0, Units.ext hv⟩
  let : RootableBy ℂˣ ℤ := Group.rootableByIntOfRootableByNat _
  exact ⟨(zpowersHom ℂˣ (RootableBy.root u (f x))).comp f.toAddMonoidHom.toMultiplicative,
    RootableBy.root_cancel _ hf⟩

/-- Positive real characters separate lattice points, so one may isolate weights
inside a real Lie algebra. -/
private theorem separate {x y : Y} (h : x ≠ y) :
    ∃ (z : Multiplicative Y →* ℂˣ) (r : ℝ), (z (ofAdd y) : ℂ) = r ∧
      (z (ofAdd x) : ℂ) ≠ r := by
  obtain ⟨f, hf⟩ := coord (sub_ne_zero.mpr h)
  let two : ℂˣ := Units.mk0 2 two_ne_zero
  refine ⟨(zpowersHom ℂˣ two).comp f.toAddMonoidHom.toMultiplicative, 2 ^ f y, ?_, ?_⟩
  · change ((two ^ f y : ℂˣ) : ℂ) = _
    simp [two]
  · change ((two ^ f x : ℂˣ) : ℂ) ≠ _
    intro e
    have h' : ((2 : ℂ) ^ f x) = (2 : ℂ) ^ f y := by simpa [two] using e
    have h'' : (2 : ℝ) ^ f x = 2 ^ f y := by
      apply Complex.ofReal_injective
      simpa using h'
    apply hf
    rw [map_sub, sub_eq_zero]
    exact zpow_right_injective₀ (by norm_num : (0 : ℝ) < 2) (by norm_num) h''

variable {n : ℕ}
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ

/-- Powers of an eigenvector for conjugation with eigenvalue two have distinct
weights as long as they are nonzero. -/
private theorem nilpotent {X : Mat} (g : ComplexGL n)
    (h : g.val * X * g⁻¹.val = (2 : ℂ) • X) : IsNilpotent X := by
  let f : Module.End ℂ Mat := (LinearMap.mulRight ℂ g⁻¹.val).comp (LinearMap.mulLeft ℂ g.val)
  have hinj : Function.Injective (fun k : ℕ => (2 : ℂ) ^ k) := by
    intro m k e
    have he := congrArg norm e
    simp only [norm_pow, Complex.norm_two] at he
    exact (pow_right_strictMono₀ (by norm_num : (1 : ℝ) < 2)).injective he
  by_contra hn
  apply Set.infinite_range_of_injective hinj
  apply f.finite_hasEigenvalue.subset
  rintro _ ⟨k, rfl⟩
  refine Module.End.hasEigenvalue_of_hasEigenvector (x := X ^ k)
    ⟨Module.End.mem_eigenspace_iff.mpr ?_, fun he => hn ⟨k, he⟩⟩
  change g.val * X ^ k * g⁻¹.val = (2 : ℂ) ^ k • X ^ k
  rw [← Units.conj_pow, h, smul_pow]

private theorem polynomial_exp {X : Mat} (h : IsNilpotent X) (i j : Fin n) :
    ∃ p : Polynomial ℂ, ∀ t : ℂ, (exp (t • X)) i j = p.eval t := by
  obtain ⟨m, hm⟩ := h
  refine ⟨∑ k ∈ Finset.range m, Polynomial.C (k.factorial : ℂ)⁻¹ *
    Polynomial.X ^ k * Polynomial.C ((X ^ k) i j), fun t => ?_⟩
  rw [exp_eq_tsum ℂ]
  dsimp only
  rw [tsum_eq_sum (s := Finset.range m), Matrix.sum_apply, Polynomial.eval_finsetSum]
  · simp [smul_pow, Matrix.smul_apply, mul_assoc]
    exact Finset.sum_congr rfl fun k _ => by rw [mul_comm (t ^ k)]
  · intro k hk
    rw [smul_pow, pow_eq_zero_of_le (le_of_not_gt (mt Finset.mem_range.mpr hk)) hm,
      smul_zero, smul_zero]

section Weight

variable {D : Subgroup (ComplexGL n)} {j : (Multiplicative Y →* ℂˣ) →* ComplexGL n}

omit [Module.Free ℤ Y] in
/-- Exponentiating a weight vector intertwines conjugation and scaling. -/
private theorem exp_conj_weight {x : Y} {X : Mat}
    (hw : ∀ z : Multiplicative Y →* ℂˣ, (j z).val * X * (j z)⁻¹.val = (z (ofAdd x) : ℂ) • X)
    (z : Multiplicative Y →* ℂˣ) (t : ℂ) :
    j z * expUnit Mat (t • X) * (j z)⁻¹ = expUnit Mat (((z (ofAdd x) : ℂ) * t) • X) := by
  rw [← expUnit_conj, mul_smul_comm, smul_mul_assoc, hw, smul_smul, mul_comm t]

private theorem exp_injective {x : Y} {X : Mat} (hx : x ≠ 0) (hX : X ≠ 0)
    (hw : ∀ z : Multiplicative Y →* ℂˣ, (j z).val * X * (j z)⁻¹.val = (z (ofAdd x) : ℂ) • X) :
    Function.Injective (fun t : ℂ => expUnit Mat (t • X)) := by
  intro r s e
  have he : (fun t : ℂ => exp (t • r • X)) = fun t : ℂ => exp (t • s • X) := by
    funext t
    by_cases ht : t = 0
    · simp [ht]
    obtain ⟨z, hz⟩ := evaluate hx (Units.mk0 t ht)
    rw [smul_smul, smul_smul]
    change (expUnit Mat ((t * r) • X)).val = (expUnit Mat ((t * s) • X)).val
    have ht' : t = (z (ofAdd x) : ℂ) := (congrArg Units.val hz).symm
    rw [ht', ← exp_conj_weight hw, ← exp_conj_weight hw]
    exact congrArg (fun u : ComplexGL n => (j z * u * (j z)⁻¹).val) e
  have hr := hasDerivAt_exp_smul_const (𝕂 := ℂ) (r • X) 0
  have hs := hasDerivAt_exp_smul_const (𝕂 := ℂ) (s • X) 0
  rw [he] at hr
  have e' : r • X = s • X := by simpa using hr.unique hs
  exact smul_left_injective ℂ hX e'

private theorem exp_mem {x : Y} {X : Mat} (hD : IsClosed (D : Set (ComplexGL n))) (hj : j.range ≤ D)
    (hx : x ≠ 0) (hX : X ∈ lieSubmodule D hD)
    (hw : ∀ z : Multiplicative Y →* ℂˣ, (j z).val * X * (j z)⁻¹.val = (z (ofAdd x) : ℂ) • X) (t : ℂ) :
    expUnit Mat (t • X) ∈ D := by
  by_cases ht : t = 0
  · rw [ht, zero_smul, show expUnit Mat 0 = 1 from Units.ext exp_zero]
    exact D.one_mem
  obtain ⟨z, hz⟩ := evaluate hx (Units.mk0 t ht)
  have hmem : j z ∈ D := hj ⟨z, rfl⟩
  have h := conj_mem_lieSubmodule hD hmem hX
  rw [hw, hz, Units.val_mk0] at h
  exact expUnit_mem_of_mem_lieSubmodule hD h

end Weight

section Diagonal

variable {D : Subgroup (ComplexGL n)} {j : (Multiplicative Y →* ℂˣ) →* ComplexGL n}
  {p : ComplexGL n} {w : Fin n → Y}

private def entry (p : ComplexGL n) (X : Mat) (q : Fin n × Fin n) : ℂ :=
  (p.val * X * p⁻¹.val) q.1 q.2

private theorem entry_ext (p : ComplexGL n) {X X' : Mat}
    (h : ∀ i, entry p X i = entry p X' i) : X = X' := by
  have he : p.val * X * p⁻¹.val = p.val * X' * p⁻¹.val :=
    Matrix.ext fun i k => h (i,k)
  have := congrArg (fun V : Mat => p⁻¹.val * V * p.val) he
  simpa only [mul_assoc, Units.inv_mul, Units.inv_mul_cancel_left, mul_one] using this

private theorem entry_scale (p : ComplexGL n) (X : Mat) (c : ℂ) (q : Fin n × Fin n) :
    entry p (c • X) q = c * entry p X q := by
  simp only [entry, mul_smul_comm, smul_mul_assoc, Matrix.smul_apply, smul_eq_mul]

omit [Module.Free ℤ Y] in
private theorem entry_conj
    (hp : ∀ z, (p * j z * p⁻¹).val = Matrix.diagonal (fun i => (z (ofAdd (w i)) : ℂ)))
    (z : Multiplicative Y →* ℂˣ) (X : Mat) (q : Fin n × Fin n) :
    entry p ((j z).val * X * (j z)⁻¹.val) q =
      (z (ofAdd (w q.1 - w q.2)) : ℂ) * entry p X q := by
  have he : p.val * ((j z).val * X * (j z)⁻¹.val) * p⁻¹.val =
      (p * j z * p⁻¹).val * (p.val * X * p⁻¹.val) * (p * j z⁻¹ * p⁻¹).val := by
    rw [show j z⁻¹ = (j z)⁻¹ from map_inv j z]
    simp only [Units.val_mul, mul_assoc, Units.inv_mul_cancel_left]
  unfold entry
  rw [he, hp, hp, Matrix.mul_diagonal, Matrix.diagonal_mul, ofAdd_sub, map_div,
    Units.val_div_eq_div_val, MonoidHom.inv_apply, Units.val_inv_eq_inv_val, div_eq_mul_inv]
  ring

/-- Keep a prescribed nonzero coordinate and erase a finite set of coordinates
of other weights by subtracting real scalar multiples of the original vector. -/
private theorem erase (hD : IsClosed (D : Set (ComplexGL n))) (hj : j.range ≤ D)
    (hp : ∀ z, (p * j z * p⁻¹).val = Matrix.diagonal (fun i => (z (ofAdd (w i)) : ℂ)))
    {X : Mat} (hX : X ∈ lieSubmodule D hD) (q : Fin n × Fin n) (hq : entry p X q ≠ 0)
    (s : Finset (Fin n × Fin n)) :
    ∃ V ∈ lieSubmodule D hD, entry p V q ≠ 0 ∧ ∀ i ∈ s,
      w q.1 - w q.2 ≠ w i.1 - w i.2 → entry p V i = 0 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨X, hX, hq, by simp⟩
  | @insert k s _ ih =>
    obtain ⟨V, hV, hqV, hs⟩ := ih
    by_cases hk : w q.1 - w q.2 = w k.1 - w k.2
    · refine ⟨V, hV, hqV, fun i hi hne => hs i ?_ hne⟩
      exact (Finset.mem_insert.mp hi).resolve_left (by rintro rfl; exact hne hk)
    obtain ⟨z, r, hr, hn⟩ := separate hk
    let V' := (j z).val * V * (j z)⁻¹.val - r • V
    have he : ∀ i : Fin n × Fin n, entry p V' i =
        ((z (ofAdd (w i.1 - w i.2)) : ℂ) - r) * entry p V i := by
      intro i
      have he' : r • V = (r : ℂ) • V := (Complex.coe_smul r V).symm
      rw [sub_mul, ← entry_conj hp, ← entry_scale]
      simp only [V', he', entry, mul_sub, sub_mul, Matrix.sub_apply]
    refine ⟨V', (lieSubmodule D hD).sub_mem (conj_mem_lieSubmodule hD (hj ⟨z, rfl⟩) hV)
      ((lieSubmodule D hD).smul_mem r hV), ?_, fun i hi hne => ?_⟩
    · rw [he]; exact mul_ne_zero (sub_ne_zero.mpr hn) hqV
    · rw [he]
      rcases Finset.mem_insert.mp hi with rfl | hi
      · rw [hr, sub_self, zero_mul]
      · rw [hs i hi hne, mul_zero]

private theorem exists_weight (hD : IsClosed (D : Set (ComplexGL n))) (hj : j.range ≤ D)
    (hp : ∀ z, (p * j z * p⁻¹).val = Matrix.diagonal (fun i => (z (ofAdd (w i)) : ℂ)))
    {X : Mat} (hX : X ∈ lieSubmodule D hD) (q : Fin n × Fin n) (hq : entry p X q ≠ 0) :
    ∃ V ∈ lieSubmodule D hD, V ≠ 0 ∧ ∀ z : Multiplicative Y →* ℂˣ,
      (j z).val * V * (j z)⁻¹.val = (z (ofAdd (w q.1 - w q.2)) : ℂ) • V := by
  obtain ⟨V, hV, hn, hv⟩ := erase hD hj hp hX q hq Finset.univ
  refine ⟨V, hV, fun h => hn (by simp [h, entry]), fun z => entry_ext p fun i => ?_⟩
  rw [entry_conj hp, entry_scale]
  by_cases he : w q.1 - w q.2 = w i.1 - w i.2
  · rw [he]
  · rw [hv i (Finset.mem_univ i) he, mul_zero, mul_zero]

end Diagonal

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
variable {L : MatrixLGroup Gal(AlgebraicClosure F/F)}
local notation "K" => AlgebraicClosure F

/-- Every nonzero weight in the Lie algebra occurs on a polynomial root group. -/
private theorem root_of_weight (a : Choice F G) {j : TorusDualPoints a →* ComplexGL L.n}
    (hD : IsClosed (L.dual : Set (ComplexGL L.n))) (hj : j.range ≤ L.dual)
    {x : a.lattice K} (hx : x ≠ 0) {X : Matrix (Fin L.n) (Fin L.n) ℂ}
    (hX : X ∈ lieSubmodule L.dual hD) (hne : X ≠ 0)
    (hw : ∀ z : TorusDualPoints a, (j z).val * X * (j z)⁻¹.val = (z (ofAdd x) : ℂ) • X) :
    IsDualRoot a L j x := by
  have : Module.Free ℤ (a.lattice K) :=
    (isSplitTorus_baseChange_of_isSepClosure a.torus a.isMaximal.1).free_finite_cocharacterLattice.1
  obtain ⟨z, hz⟩ := evaluate hx (Units.mk0 2 two_ne_zero)
  have hn := nilpotent (X := X) (j z) (by rw [hw, hz, Units.val_mk0])
  refine ⟨hx, fun t : ℂ => expUnit _ (t • X), exp_injective hx hne hw, ?_,
    exp_mem hD hj hx hX hw, polynomial_exp hn, exp_conj_weight hw⟩
  intro r s
  dsimp only
  rw [add_smul, expUnit_add_of_commute (((Commute.refl X).smul_left r).smul_right s)]

/-- Killing all coroots gives the identity action on every Lie algebra entry. -/
theorem central (M : DualModel F G L) (hG : IsConnectedReductive G) (a : Choice F G)
    (z : TorusDualPoints a) (hz : toScDual a z = 1) : M.embed a z ∈ Endoscopy.Data.center L := by
  have : Module.Free ℤ (a.lattice K) :=
    (isSplitTorus_baseChange_of_isSepClosure a.torus a.isMaximal.1).free_finite_cocharacterLattice.1
  obtain ⟨-, hj, ⟨p, w, hp⟩, -, ⟨h, J, _, P, hP, -, hcoroot⟩, -⟩ := M.isDual a
  have hD := Endoscopy.Data.StandardOutKernel.isClosed_dual M.algebraic
  have hmem : M.embed a z ∈ L.dual := hj ⟨z, rfl⟩
  refine ⟨hmem, Subgroup.mem_centralizer_iff.mpr fun k hk =>
    commute_of_forall_commute_expUnit hD L.connected hmem ?_ hk⟩
  intro X hX
  have he : (M.embed a z).val * X * (M.embed a z)⁻¹.val = X := by
    apply entry_ext p
    intro q
    rw [entry_conj hp]
    by_cases hq : entry p X q = 0
    · rw [hq, mul_zero]
    suffices h1 : z (ofAdd (w q.1 - w q.2)) = 1 by rw [h1, Units.val_one, one_mul]
    by_cases hx : w q.1 - w q.2 = 0
    · rw [hx, ofAdd_zero, map_one]
    obtain ⟨V, hV, hn, hw⟩ := exists_weight hD hj hp hX q hq
    have hr : w q.1 - w q.2 ∈ Set.range P.coroot := by
      rw [hcoroot]
      exact root_of_weight a hD hj hx hV hn hw
    have hc : w q.1 - w q.2 ∈ a.corootImage K := by
      rw [Choice.corootImage_eq_corootSpan hG a hP]
      exact Submodule.subset_span hr
    obtain ⟨ν, hν⟩ := hc
    rw [← hν]
    exact DFunLike.congr_fun hz (ofAdd ν)
  have hc := expUnit_conj (M.embed a z) X
  rw [he] at hc
  exact (mul_inv_eq_iff_eq_mul.mp hc.symm).symm

end DualModelCentre

/-- Restriction to the simply connected torus kills precisely the dual centre. -/
theorem dualModelCentre : DualModelCentreStatement := by
  intro F _ _ G L M hG a z
  exact ⟨fun hz => toScDual_eq_one_of_central M hG a fun k hk =>
    (Subgroup.mem_centralizer_iff.mp hz.2 k hk).symm, DualModelCentre.central M hG a z⟩

end Langlands.Stabilization.Elliptic
