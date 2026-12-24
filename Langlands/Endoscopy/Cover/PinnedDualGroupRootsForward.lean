import Langlands.Endoscopy.Cover.PinnedDualGroupLSplitting
import Langlands.Endoscopy.Cover.PinnedDualGroupRoots
import Langlands.Topology.ComplexCharacterExtension
import Langlands.Stabilization.Elliptic.DualModel.Tangent
import Langlands.GroupScheme.Rational.WeightShiftReflection
import Langlands.GroupScheme.Rational.PathFundamentalWeights
import Langlands.GroupScheme.Rational.PathCorootMatrices
import Langlands.GroupScheme.Lie.UnipotentTangent
import Langlands.GroupScheme.Torus.SurjectionIsogenySectionProof

/-! # Root homomorphisms for pinned dual groups come from coroots

A homomorphism `u : ℂ → GL_n(ℂ)` normalized by the dual torus `j(T̂)` with the scaling character
`t ↦ t(y)`, for `y` of infinite order, has Laurent-polynomial entries (diagonalize `j(T̂)`),
hence polynomial entries (additivity). If it is nontrivial it is injective, so its velocity at
`0` is nonzero. For a pinned dual group `D`, the values of `u` lie in the matrices of the complex
points of `D.group`, so the velocity is the differential of a Lie algebra vector; it shifts the
torus weights by the character matched with `y`, so that character is a root and `y` is a
coroot. Together with the converse in `Langlands.Endoscopy.Cover.PinnedDualGroupRoots` this
proves `PinnedDualGroup.RootsStatement`. -/

noncomputable section

open Multiplicative Polynomial
open scoped Matrix

namespace Langlands.Endoscopy.Cover

namespace RootsForward

open Langlands.Stabilization.Elliptic.DualModelConstruction

/-- Functions `f : ℂ → ℂ` that agree on `ℂ^×` with a Laurent polynomial: `r ^ N * f r = p(r)`
for some `N` and some polynomial `p`, for every `r ≠ 0`. -/
def laurentFunctions : Submodule ℂ (ℂ → ℂ) where
  carrier := {f | ∃ (N : ℕ) (p : ℂ[X]), ∀ r : ℂ, r ≠ 0 → r ^ N * f r = p.eval r}
  zero_mem' := ⟨0, 0, fun r _ => by simp⟩
  add_mem' := by
    rintro f g ⟨N, p, hp⟩ ⟨M, q, hq⟩
    refine ⟨N + M, X ^ M * p + X ^ N * q, fun r hr => ?_⟩
    simp only [Pi.add_apply, eval_add, eval_mul, eval_pow, eval_X, ← hp r hr, ← hq r hr]
    ring
  smul_mem' := by
    rintro c f ⟨N, p, hp⟩
    refine ⟨N, C c * p, fun r hr => ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, eval_mul, eval_C, ← hp r hr]
    ring

theorem mem_laurentFunctions {f : ℂ → ℂ} :
    f ∈ laurentFunctions ↔ ∃ (N : ℕ) (p : ℂ[X]), ∀ r : ℂ, r ≠ 0 → r ^ N * f r = p.eval r :=
  Iff.rfl

theorem mem_laurentFunctions_of_eq {f g : ℂ → ℂ} (hg : g ∈ laurentFunctions)
    (h : ∀ r : ℂ, r ≠ 0 → f r = g r) : f ∈ laurentFunctions := by
  obtain ⟨N, p, hp⟩ := hg
  exact ⟨N, p, fun r hr => by rw [h r hr]; exact hp r hr⟩

/-- Laurent monomials `r ↦ r ^ m * c`. -/
theorem zpow_mul_mem_laurentFunctions (m : ℤ) (c : ℂ) :
    (fun r : ℂ => r ^ m * c) ∈ laurentFunctions := by
  refine ⟨m.natAbs, C c * X ^ (m.natAbs + m).toNat, fun r hr => ?_⟩
  simp only [eval_mul, eval_C, eval_pow, eval_X]
  have h0 : (0 : ℤ) ≤ m.natAbs + m := by omega
  rw [← zpow_natCast r (m.natAbs + m).toNat, Int.toNat_of_nonneg h0, zpow_add₀ hr,
    zpow_natCast]
  ring

/-- Finitely many functions of `laurentFunctions` admit a common exponent. -/
theorem exists_common_laurent {ι : Type*} [Fintype ι] (f : ι → ℂ → ℂ)
    (hf : ∀ i, f i ∈ laurentFunctions) :
    ∃ (N : ℕ) (p : ι → ℂ[X]), ∀ i r, r ≠ 0 → r ^ N * f i r = (p i).eval r := by
  choose N p hp using fun i => mem_laurentFunctions.mp (hf i)
  refine ⟨Finset.univ.sup N, fun i => X ^ (Finset.univ.sup N - N i) * p i, fun i r hr => ?_⟩
  have hle : N i ≤ Finset.univ.sup N := Finset.le_sup (Finset.mem_univ i)
  rw [eval_mul, eval_pow, eval_X, ← hp i r hr, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hle]

/-- A polynomial is determined by its values off a finite set of complex numbers. -/
theorem poly_eq_of_eval_eq_off (p q : ℂ[X]) (S : Finset ℂ)
    (h : ∀ r : ℂ, r ∉ S → p.eval r = q.eval r) : p = q :=
  Polynomial.eq_of_infinite_eval_eq p q
    ((S : Set ℂ).toFinite.infinite_compl.mono fun r hr => h r hr)

/-! ### Characters of an abelian group with values in `ℂ^×` -/

/-- If every character trivial on `y` is trivial on `w`, then `w` is an integer multiple of
`y`. -/
theorem mem_zmultiples_of_dualPoint {Y : Type*} [AddCommGroup Y] {y w : Y}
    (h : ∀ t : Multiplicative Y →* ℂˣ, t (ofAdd y) = 1 → t (ofAdd w) = 1) :
    w ∈ AddSubgroup.zmultiples y := by
  by_contra hw
  have hq : (QuotientAddGroup.mk w : Y ⧸ AddSubgroup.zmultiples y) ≠ 0 := by
    rwa [Ne, QuotientAddGroup.eq_zero_iff]
  obtain ⟨χ, hχ⟩ := exists_dualPoint_ne_one hq
  let t : Multiplicative Y →* ℂˣ :=
    χ.comp (QuotientAddGroup.mk' (AddSubgroup.zmultiples y)).toMultiplicative
  apply hχ
  refine h t ?_
  change χ (ofAdd (QuotientAddGroup.mk y : Y ⧸ AddSubgroup.zmultiples y)) = 1
  rw [(QuotientAddGroup.eq_zero_iff y).mpr (AddSubgroup.mem_zmultiples y), ofAdd_zero, map_one]

/-- An element of infinite order takes every value in `ℂ^×` under some character. -/
theorem exists_dualPoint_apply_eq {Y : Type*} [AddCommGroup Y] {y : Y}
    (hy : ∀ n : ℤ, n • y = 0 → n = 0) (z : ℂˣ) :
    ∃ t : Multiplicative Y →* ℂˣ, t (ofAdd y) = z := by
  let f : Multiplicative ℤ →* Multiplicative Y := (zmultiplesHom Y y).toMultiplicative
  have hf : Function.Injective f := by
    intro a b hab
    have hab' : toAdd a • y = toAdd b • y := congrArg toAdd hab
    have h0 : (toAdd a - toAdd b) • y = 0 := by rw [sub_smul, hab', sub_self]
    exact toAdd.injective (sub_eq_zero.mp (hy _ h0))
  obtain ⟨χ, hχ⟩ := Langlands.Topology.exists_complex_character_extension f hf (zpowersHom ℂˣ z)
  refine ⟨χ, ?_⟩
  have h1 := DFunLike.congr_fun hχ (ofAdd 1)
  simpa [f] using h1

/-- A function on `ℂ` which transforms under the characters `t` of `Y` by `t(w)` when its
variable is rescaled by `t(y)`, for `y` of infinite order, is a Laurent monomial on `ℂ^×`. -/
theorem mem_laurentFunctions_of_scaling {Y : Type*} [AddCommGroup Y] {y w : Y}
    (hy : ∀ n : ℤ, n • y = 0 → n = 0) {f : ℂ → ℂ}
    (hf : ∀ (t : Multiplicative Y →* ℂˣ) (r : ℂ),
      f ((t (ofAdd y) : ℂ) * r) = (t (ofAdd w) : ℂ) * f r) :
    f ∈ laurentFunctions := by
  by_cases h0 : ∀ r : ℂ, r ≠ 0 → f r = 0
  · exact ⟨0, 0, fun r hr => by simp [h0 r hr]⟩
  push Not at h0
  obtain ⟨r₀, -, hf₀⟩ := h0
  have hker : ∀ t : Multiplicative Y →* ℂˣ, t (ofAdd y) = 1 → t (ofAdd w) = 1 := by
    intro t ht
    have h1 := hf t r₀
    rw [ht, Units.val_one, one_mul] at h1
    apply Units.ext
    rw [Units.val_one]
    have h2 : ((t (ofAdd w) : ℂ) - 1) * f r₀ = 0 := by rw [sub_mul, ← h1, one_mul, sub_self]
    exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_right hf₀)
  obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.mp (mem_zmultiples_of_dualPoint hker)
  refine mem_laurentFunctions_of_eq (zpow_mul_mem_laurentFunctions m (f 1)) fun r hr => ?_
  obtain ⟨t, ht⟩ := exists_dualPoint_apply_eq hy (Units.mk0 r hr)
  have h1 := hf t 1
  rw [mul_one, ht, ← hm, ofAdd_zsmul, map_zpow, ht, Units.val_zpow_eq_zpow_val,
    Units.val_mk0] at h1
  exact h1

/-! ### Torus-equivariant one-parameter subgroups -/

section Equivariant

variable {m : Type} [Fintype m] [DecidableEq m] {ι : Type*} [Fintype ι]

omit [Fintype ι] in
/-- In a basis of eigenvectors of `M`, the coordinates of `M v` are those of `v` multiplied by
the eigenvalues. -/
theorem repr_mulVec_of_eigen (B : Module.Basis ι ℂ (m → ℂ)) (M : Matrix m m ℂ) (c : ι → ℂ)
    (hM : ∀ i, M *ᵥ B i = c i • B i) (v : m → ℂ) (i : ι) :
    B.repr (M *ᵥ v) i = c i * B.repr v i := by
  classical
  have h : (B.coord i).comp (Matrix.toLin' M) = c i • B.coord i := by
    refine B.ext fun l => ?_
    simp only [LinearMap.comp_apply, Matrix.toLin'_apply, hM, Module.Basis.coord_apply, map_smul,
      Module.Basis.repr_self, LinearMap.smul_apply, smul_eq_mul]
    rw [Finsupp.single_apply]
    split_ifs with hl
    · rw [hl]
    · rw [mul_zero, mul_zero]
  simpa using LinearMap.congr_fun h v

variable {Y : Type*} [AddCommGroup Y]

/-- If the matrices `j t` are diagonal in a basis `B`, with eigenvalue `t(wt i)` on `B i`, and
conjugation by `j t` rescales the parameter of `u` by `t(y)` for some `y` of infinite order,
then the entries of `u` are Laurent functions. -/
theorem laurent_entries_of_eigenbasis {y : Y} (hy : ∀ n : ℤ, n • y = 0 → n = 0)
    (j : (Multiplicative Y →* ℂˣ) →* GL m ℂ) (u : ℂ → GL m ℂ)
    (hconj : ∀ t r, j t * u r * (j t)⁻¹ = u ((t (ofAdd y) : ℂ) * r))
    (B : Module.Basis ι ℂ (m → ℂ)) (wt : ι → Y)
    (hB : ∀ t i, (j t : Matrix m m ℂ) *ᵥ B i = (t (ofAdd (wt i)) : ℂ) • B i) (a b : m) :
    (fun r => (u r : Matrix m m ℂ) a b) ∈ laurentFunctions := by
  let f : ι → ι → ℂ → ℂ := fun i k r => B.repr ((u r : Matrix m m ℂ) *ᵥ B k) i
  have hf : ∀ i k, f i k ∈ laurentFunctions := by
    intro i k
    refine mem_laurentFunctions_of_scaling (w := wt i - wt k) hy fun t r => ?_
    have hinv : ((j t)⁻¹ : GL m ℂ) = j t⁻¹ := (map_inv j t).symm
    have hk : (((j t)⁻¹ : GL m ℂ) : Matrix m m ℂ) *ᵥ B k = (t (ofAdd (wt k)) : ℂ)⁻¹ • B k := by
      rw [hinv, hB, MonoidHom.inv_apply, Units.val_inv_eq_inv_val]
    simp only [f]
    rw [← hconj, Units.val_mul, Units.val_mul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hk,
      Matrix.mulVec_smul, Matrix.mulVec_smul, map_smul, Finsupp.smul_apply, smul_eq_mul,
      repr_mulVec_of_eigen B _ _ (hB t), ofAdd_sub, _root_.map_div, Units.val_div_eq_div_val]
    have h0 : (t (ofAdd (wt k)) : ℂ) ≠ 0 := Units.ne_zero _
    field_simp
  have hfun : (fun r => (u r : Matrix m m ℂ) a b) =
      ∑ k, ∑ i, (B.repr (Pi.single b 1) k * B i a) • f i k := by
    funext r
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, f]
    have h1 : (u r : Matrix m m ℂ) a b = ((u r : Matrix m m ℂ) *ᵥ Pi.single b 1) a := by
      rw [Matrix.mulVec_single_one]
      rfl
    rw [h1]
    conv_lhs => rw [← B.sum_repr (Pi.single b 1)]
    rw [Matrix.mulVec_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
    conv_lhs => rw [← B.sum_repr ((u r : Matrix m m ℂ) *ᵥ B k)]
    rw [Finset.sum_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Pi.smul_apply, smul_eq_mul]
    ring
  rw [hfun]
  exact Submodule.sum_mem _ fun k _ => Submodule.sum_mem _ fun i _ =>
    Submodule.smul_mem _ _ (hf i k)

/-- The polynomial identity behind `polyCurve_of_laurent`: if `r ^ N u(r) = P(r)` on `ℂ^×`,
then `X^N P(X + 1) = (X + 1)^N P(X) u(1)`. -/
theorem laurent_shift_identity (u : ℂ → GL m ℂ) (hadd : ∀ r s, u (r + s) = u r * u s) (N : ℕ)
    (P : m → m → ℂ[X])
    (hP : ∀ r : ℂ, r ≠ 0 → ∀ a b, r ^ N * (u r : Matrix m m ℂ) a b = (P a b).eval r) (a b : m) :
    X ^ N * (P a b).comp (X + 1) =
      (X + 1) ^ N * ∑ c, P a c * C ((u 1 : Matrix m m ℂ) c b) := by
  apply poly_eq_of_eval_eq_off _ _ {0, -1}
  intro r hr
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
  have hr1 : r + 1 ≠ 0 := fun h => hr.2 (eq_neg_of_add_eq_zero_left h)
  simp only [eval_mul, eval_pow, eval_X, eval_comp, eval_add, eval_one, eval_finsetSum, eval_C]
  rw [← hP (r + 1) hr1, hadd, Units.val_mul, Matrix.mul_apply, Finset.mul_sum, Finset.mul_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← hP r hr.1]
  ring

/-- An additive map `ℂ → GL_m(ℂ)` whose entries are Laurent functions has polynomial entries. -/
theorem polyCurve_of_laurent (u : ℂ → GL m ℂ) (hadd : ∀ r s, u (r + s) = u r * u s)
    (hl : ∀ a b, (fun r => (u r : Matrix m m ℂ) a b) ∈ laurentFunctions) : PolyCurve u := by
  have hu0 : u 0 = 1 := by
    have h := hadd 0 0
    rw [add_zero] at h
    exact (mul_eq_left.mp h.symm)
  suffices key : ∀ (N : ℕ) (P : m → m → ℂ[X]),
      (∀ r : ℂ, r ≠ 0 → ∀ a b, r ^ N * (u r : Matrix m m ℂ) a b = (P a b).eval r) →
        ∀ a b, ∃ p : ℂ[X], ∀ r, (u r : Matrix m m ℂ) a b = p.eval r by
    obtain ⟨N, P, hP⟩ := exists_common_laurent
      (fun ab : m × m => fun r => (u r : Matrix m m ℂ) ab.1 ab.2) fun ab => hl ab.1 ab.2
    exact ⟨hadd, key N (fun a b => P (a, b)) (fun r hr a b => hP (a, b) r hr)⟩
  intro N
  induction N with
  | zero =>
    intro P hP
    have hP' : ∀ r : ℂ, r ≠ 0 → ∀ a b, (u r : Matrix m m ℂ) a b = (P a b).eval r := by
      intro r hr a b
      simpa using hP r hr a b
    let M0 : Matrix m m ℂ := fun a c => (P a c).eval 0
    have hM : M0 * (u 1 : Matrix m m ℂ) = (u 1 : Matrix m m ℂ) := by
      ext a b
      have h := congrArg (Polynomial.eval 0) (laurent_shift_identity u hadd 0 P hP a b)
      simp only [pow_zero, one_mul, eval_comp, eval_add, eval_X, eval_one, zero_add,
        eval_finsetSum, eval_mul, eval_C] at h
      rw [Matrix.mul_apply, hP' 1 one_ne_zero, h]
    have hM1 : M0 = 1 := by
      have h := congrArg (· * ((u 1)⁻¹ : GL m ℂ).val) hM
      simp only [mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one] at h
      exact h
    intro a b
    refine ⟨P a b, fun r => ?_⟩
    by_cases hr : r = 0
    · subst hr
      rw [hu0]
      exact (congrFun (congrFun hM1 a) b).symm
    · exact hP' r hr a b
  | succ N ih =>
    intro P hP
    have hdvd : ∀ a b, X ∣ P a b := by
      intro a b
      have h := congrArg (Polynomial.eval (-1)) (laurent_shift_identity u hadd (N + 1) P hP a b)
      simp only [eval_mul, eval_pow, eval_X, eval_comp, eval_add, eval_one, neg_add_cancel,
        zero_pow (Nat.succ_ne_zero N), zero_mul] at h
      rw [Polynomial.X_dvd_iff, coeff_zero_eq_eval_zero]
      exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
    choose Q hQ using hdvd
    refine ih Q fun r hr a b => ?_
    have h := hP r hr a b
    rw [hQ a b, eval_mul, eval_X, pow_succ, mul_comm (r ^ N) r, mul_assoc] at h
    exact mul_left_cancel₀ hr h

/-- An additive map `u : ℂ → GL_m(ℂ)` normalized by `j` with a scaling character of infinite
order, and not identically `1`, is injective. -/
theorem injective_of_conj {y : Y} (hy : ∀ n : ℤ, n • y = 0 → n = 0)
    (j : (Multiplicative Y →* ℂˣ) →* GL m ℂ) (u : ℂ → GL m ℂ)
    (hadd : ∀ r s, u (r + s) = u r * u s)
    (hconj : ∀ t r, j t * u r * (j t)⁻¹ = u ((t (ofAdd y) : ℂ) * r))
    (hne : ∃ r, u r ≠ 1) : Function.Injective u := by
  intro r s h
  by_contra hrs
  have hd : r - s ≠ 0 := sub_ne_zero.mpr hrs
  have hu0 : u 0 = 1 := by
    have h' := hadd 0 0
    rw [add_zero] at h'
    exact (mul_eq_left.mp h'.symm)
  have h1 : u (r - s) = 1 := by
    have h' := hadd (r - s) s
    rw [sub_add_cancel, h] at h'
    exact mul_eq_right.mp h'.symm
  obtain ⟨z, hz⟩ := hne
  by_cases hz0 : z = 0
  · exact hz (hz0 ▸ hu0)
  obtain ⟨t, ht⟩ := exists_dualPoint_apply_eq hy (Units.mk0 (z / (r - s)) (div_ne_zero hz0 hd))
  have h2 := hconj t (r - s)
  rw [h1, mul_one, mul_inv_cancel, ht, Units.val_mk0, div_mul_cancel₀ z hd] at h2
  exact hz h2.symm

/-- Conjugation rescaling the parameter of a polynomial curve rescales its velocity. -/
theorem velocity_conj {u : ℂ → GL m ℂ} (hu : PolyCurve u) (g : GL m ℂ) (lam : ℂ)
    (h : ∀ r, g * u r * g⁻¹ = u (lam * r)) :
    (g : Matrix m m ℂ) * hu.velocity * ((g⁻¹ : GL m ℂ) : Matrix m m ℂ) = lam • hu.velocity := by
  ext a b
  have hp : ∑ d, ∑ c, C ((g : Matrix m m ℂ) a c) * hu.mat c d *
      C (((g⁻¹ : GL m ℂ) : Matrix m m ℂ) d b) = (hu.mat a b).comp (C lam * X) := by
    apply Polynomial.funext
    intro r
    rw [eval_comp, eval_mul, eval_C, eval_X, hu.mat_eval_apply, ← h r]
    simp only [eval_finsetSum, eval_mul, eval_C, hu.mat_eval_apply, Units.val_mul,
      Matrix.mul_apply, Finset.sum_mul]
  have hc := congrArg (fun p => p.coeff 1) hp
  simp only [finsetSum_coeff, coeff_C_mul, coeff_mul_C] at hc
  rw [coeff_one_comp_C_mul_X] at hc
  simp only [Matrix.mul_apply, Finset.sum_mul, Matrix.smul_apply, smul_eq_mul,
    PolyCurve.velocity, Matrix.map_apply]
  exact hc

omit [Fintype ι] in
/-- A common eigenvector of the matrices `j t`, with eigenvalues `t(z)`, has nonzero coordinates
only at basis vectors of weight `z`. -/
theorem wt_eq_of_repr_ne_zero (j : (Multiplicative Y →* ℂˣ) →* GL m ℂ)
    (B : Module.Basis ι ℂ (m → ℂ)) (wt : ι → Y)
    (hB : ∀ t i, (j t : Matrix m m ℂ) *ᵥ B i = (t (ofAdd (wt i)) : ℂ) • B i)
    {w : m → ℂ} {z : Y} (hw : ∀ t, (j t : Matrix m m ℂ) *ᵥ w = (t (ofAdd z) : ℂ) • w)
    {i : ι} (hi : B.repr w i ≠ 0) : wt i = z := by
  apply eq_of_forall_dualPoint_eq
  intro t
  have h := congrArg (fun v => B.repr v i) (hw t)
  simp only [repr_mulVec_of_eigen B _ _ (hB t), map_smul, Finsupp.smul_apply, smul_eq_mul] at h
  exact Units.ext (mul_right_cancel₀ hi h)

end Equivariant

end RootsForward

/-! ### The forward half for pinned dual groups -/

section Dual

open _root_.CategoryTheory _root_.AlgebraicGeometry
open scoped _root_.CategoryTheory.MonObj
open Langlands.GroupScheme LocalDuality TransferFactor Parameter Generic
open Langlands.Stabilization.Elliptic.DualModelConstruction RootsForward

universe u v w

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {I : Type v}
  {P : SplitPairing F K T I} {b : P.Base}
  {W : Type w} [Group W] {L : MatrixLGroup W}

namespace PinnedDualGroup

variable (D : PinnedDualGroup P b L)

include D in
/-- A nonzero cocharacter of `T_K` has infinite order: the cocharacter lattice is identified by
the pinning datum with the character lattice of a split torus, which is free. -/
theorem zsmul_eq_zero_of_ne_zero
    {y : cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj T)}
    (hy : y ≠ 0) (n : ℤ) (h : n • y = 0) : n = 0 := by
  obtain ⟨χ, rfl⟩ := D.datum.bijective_weightMap.2 y
  have hχ : χ ≠ 0 := by
    rintro rfl
    exact hy (map_zero _)
  have h' : n • χ = 0 := D.datum.bijective_weightMap.1 (by rw [map_zsmul, h, map_zero])
  obtain ⟨hfree, -⟩ :=
    TorusSurjectionIsogenySection.characterLattice_free_finite D.pinning.isSplitTorus
  exact (smul_eq_zero.mp h').resolve_right hχ

/-- The dual torus `j(T̂)` acts on the weight space of the weight `κ` of the pinning by the
character `t ↦ t(datum κ)`. -/
theorem torusEmbedding_mulVec_of_mem {κ : characterLattice D.pinning.torus} {w : Fin L.n → ℂ}
    (hw : w ∈ D.pinning.representationWeightSpace D.rep κ) (t : SplitDual F K T) :
    (D.torusEmbedding t : Matrix (Fin L.n) (Fin L.n) ℂ) *ᵥ w =
      (t (ofAdd (D.datum.weightMap κ)) : ℂ) • w := by
  have h := SplitPinning.rationalMatrix_torusPoint_mulVec_of_mem hw (D.torusPoint t)
  rw [← characterValues_apply, D.characterValues_torusPoint] at h
  exact h

/-- The velocity of a polynomial one-parameter subgroup of matrices of complex points of the
dual group is the image of a Lie algebra vector under the differential of the representation. -/
theorem exists_kernelDifferential_eq_velocity {v : ℂ → GL (Fin L.n) ℂ} (hv : PolyCurve v)
    (hmem : ∀ r, v r ∈ D.matrix.range) :
    ∃ ℓ : Additive (lieKernel D.group ℂ), D.rep.kernelDifferential ℂ ℓ = hv.velocity := by
  have hcl : IsClosedImmersion D.rep.hom.hom.left := D.isClosedSubgroup
  have hmono : Mono D.rep.hom.hom := D.isClosedSubgroup.mono_overHom
  have hrange : ∀ r : ℂ, Matrix.GeneralLinearGroup.map (Polynomial.evalRingHom r) hv.toGL ∈
      (D.rep.affineMatrix (CommAlgCat.of ℂ ℂ)).range := by
    intro r
    rw [hv.toGL_map]
    obtain ⟨x, hx⟩ := hmem r
    exact ⟨_, (Plancherel.rationalMatrix_eq_affineMatrix D.rep x).symm.trans hx⟩
  obtain ⟨x, hx⟩ := polynomial_mem_affineRange D.rep hv.toGL hrange
  let e : Polynomial ℂ →ₐ[ℂ] DualNumber ℂ := Polynomial.aeval DualNumber.eps
  let xε : Lie.AffinePoints D.group (DualNumber ℂ) :=
    (algSpec (CommRingCat.of ℂ)).map (CommAlgCat.ofHom e).op ≫ x
  have hxε : D.rep.affineMatrix (CommAlgCat.of ℂ (DualNumber ℂ)) xε =
      Matrix.GeneralLinearGroup.map e.toRingHom hv.toGL := by
    have h := MatrixRepresentation.affineMatrix_naturality D.rep
      (S := CommAlgCat.of ℂ (Polynomial ℂ)) (T := CommAlgCat.of ℂ (DualNumber ℂ))
      (CommAlgCat.ofHom e) x
    rw [hx] at h
    exact h
  have hred : D.rep.affineMatrix (CommAlgCat.of ℂ ℂ) (Lie.reduction D.group xε) = 1 := by
    rw [Lie.reduction, Lie.affineMap_apply]
    rw [MatrixRepresentation.affineMatrix_naturality, hxε]
    apply Units.ext
    ext i k
    change TrivSqZeroExt.fst (e (hv.mat i k)) = ((1 : GL (Fin L.n) ℂ) :
      Matrix (Fin L.n) (Fin L.n) ℂ) i k
    trans (hv.mat i k).eval 0
    · have := congrArg (fun f => f (hv.mat i k)) fstHom_comp_aeval_eps
      simp only [AlgHom.comp_apply] at this
      rw [show TrivSqZeroExt.fst (e (hv.mat i k)) =
        TrivSqZeroExt.fstHom ℂ ℂ ℂ (e (hv.mat i k)) from rfl, this, Polynomial.coe_aeval_eq_eval]
    · rw [hv.mat_eval_apply, hv.zero]
  have hker : xε ∈ lieKernel D.group ℂ := by
    change Lie.reduction D.group xε = 1
    exact affineMatrix_injective D.rep (CommAlgCat.of ℂ ℂ) (hred.trans (map_one _).symm)
  refine ⟨Additive.ofMul ⟨xε, hker⟩, ?_⟩
  rw [MatrixRepresentation.kernelDifferential_apply]
  have h := MatrixRepresentation.affineMatrix_lieKernel D.rep ℂ ⟨xε, hker⟩
  rw [← GeneralLinear.DualNumber.coefficients_matrixUnit
    (D.rep.tangentMatrix ℂ (Additive.toMul (Additive.ofMul ⟨xε, hker⟩)))]
  change GeneralLinear.DualNumber.coefficients
    (GeneralLinear.DualNumber.matrixUnit (D.rep.tangentMatrix ℂ ⟨xε, hker⟩)) = _
  rw [← h]
  change GeneralLinear.DualNumber.coefficients
    (D.rep.affineMatrix (CommAlgCat.of ℂ (DualNumber ℂ)) xε) = _
  rw [hxε]
  ext i k
  change TrivSqZeroExt.snd (e (hv.mat i k)) = (hv.mat i k).coeff 1
  exact snd_aeval_eps _

/-- **Forward half of `PinnedDualGroup.RootsStatement`.** A nonzero cocharacter `y` of `T_K`
with a nontrivial root homomorphism for the dual torus `j(T̂)` is a coroot of `P`. -/
theorem mem_range_coroot_of_isDualRootHom
    {y : cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj T)}
    (hy : y ≠ 0) {u : Multiplicative ℂ →* ComplexGL L.n} (hu1 : u ≠ 1)
    (hu : IsDualRootHom L.group D.torusEmbedding y u) : y ∈ Set.range P.coroot := by
  classical
  have hyt := zsmul_eq_zero_of_ne_zero D hy
  let v : ℂ → GL (Fin L.n) ℂ := fun r => u (ofAdd r)
  have hadd : ∀ r s, v (r + s) = v r * v s := fun r s => by
    simp only [v, ofAdd_add, map_mul]
  have hconj : ∀ t r, D.torusEmbedding t * v r * (D.torusEmbedding t)⁻¹ =
      v ((t (ofAdd y) : ℂ) * r) := fun t r => hu.2 t (ofAdd r)
  have hmem : ∀ r, v r ∈ D.matrix.range := by
    intro r
    have h : u (ofAdd r) ∈ L.dual := hu.1 (ofAdd r)
    rw [D.dual_eq] at h
    exact h
  -- a basis of weight vectors of the maximal torus of the pinning
  have hint : DirectSum.IsInternal (D.pinning.representationWeightSpace D.rep) :=
    DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
      (SplitPinning.iSupIndep_representationWeightSpace (p := D.pinning) D.rep)
      (D.pinning.iSup_representationWeightSpace_eq_top D.rep)
  let B := hint.collectedBasis fun κ =>
    Module.Free.chooseBasis ℂ (D.pinning.representationWeightSpace D.rep κ)
  have hfin := Module.Finite.finite_basis B
  let _ := Fintype.ofFinite (Σ κ : characterLattice D.pinning.torus,
    Module.Free.ChooseBasisIndex ℂ (D.pinning.representationWeightSpace D.rep κ))
  have hBmem : ∀ i, B i ∈ D.pinning.representationWeightSpace D.rep i.1 :=
    fun i => hint.collectedBasis_mem _ i
  let wt : (Σ κ : characterLattice D.pinning.torus,
      Module.Free.ChooseBasisIndex ℂ (D.pinning.representationWeightSpace D.rep κ)) →
      cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj T) :=
    fun i => D.datum.weightMap i.1
  have hB : ∀ t i, (D.torusEmbedding t : Matrix (Fin L.n) (Fin L.n) ℂ) *ᵥ B i =
      (t (ofAdd (wt i)) : ℂ) • B i := fun t i => D.torusEmbedding_mulVec_of_mem (hBmem i) t
  -- the curve is polynomial, injective, with nonzero velocity
  have hv : PolyCurve v :=
    polyCurve_of_laurent v hadd (laurent_entries_of_eigenbasis hyt D.torusEmbedding v hconj B wt hB)
  have hne : ∃ r, v r ≠ 1 := by
    by_contra h
    push Not at h
    exact hu1 (MonoidHom.ext fun c => h (toAdd c))
  have hinj := injective_of_conj hyt D.torusEmbedding v hadd hconj hne
  have hV0 : hv.velocity ≠ 0 := hv.velocity_ne_zero hinj
  -- the velocity shifts the weights by the character `χ` matched with `y`
  obtain ⟨χ, hχ⟩ := D.datum.bijective_weightMap.2 y
  have hshift : Matrix.toLin' hv.velocity ∈ D.pinning.representationWeightShift D.rep χ := by
    intro κ w hw
    have heig : ∀ t, (D.torusEmbedding t : Matrix (Fin L.n) (Fin L.n) ℂ) *ᵥ (hv.velocity *ᵥ w) =
        (t (ofAdd (y + D.datum.weightMap κ)) : ℂ) • (hv.velocity *ᵥ w) := by
      intro t
      have hc := velocity_conj hv (D.torusEmbedding t) _ (hconj t)
      have h1 : (D.torusEmbedding t : Matrix (Fin L.n) (Fin L.n) ℂ) * hv.velocity =
          (t (ofAdd y) : ℂ) • (hv.velocity * (D.torusEmbedding t : Matrix (Fin L.n) (Fin L.n) ℂ)) := by
        rw [← smul_mul_assoc, ← hc, mul_assoc _ _ (D.torusEmbedding t : Matrix (Fin L.n) (Fin L.n) ℂ),
          ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]
      rw [Matrix.mulVec_mulVec, h1, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec,
        D.torusEmbedding_mulVec_of_mem hw, Matrix.mulVec_smul, smul_smul, ofAdd_add, map_mul,
        Units.val_mul]
    rw [Matrix.toLin'_apply, ← B.sum_repr (hv.velocity *ᵥ w)]
    refine Submodule.sum_mem _ fun i _ => ?_
    by_cases hi : B.repr (hv.velocity *ᵥ w) i = 0
    · rw [hi, zero_smul]
      exact Submodule.zero_mem _
    · have hwi := wt_eq_of_repr_ne_zero D.torusEmbedding B wt hB heig hi
      have hκ : i.1 = κ + χ :=
        D.datum.bijective_weightMap.1 (by rw [map_add, hχ, add_comm]; exact hwi)
      exact Submodule.smul_mem _ _ (hκ ▸ hBmem i)
  -- the velocity is the differential of a Lie vector of weight `χ`, so `χ` is a root
  obtain ⟨ℓ, hℓ⟩ := D.exists_kernelDifferential_eq_velocity hv hmem
  have hmono : Mono D.rep.hom.hom := D.isClosedSubgroup.mono_overHom
  have hℓw := D.pinning.mem_weightSpace_of_kernelDifferential_mem_representationWeightShift
    D.rep hmono χ ℓ (hℓ ▸ hshift)
  have hℓ0 : ℓ ≠ 0 := by
    intro h0
    apply hV0
    rw [← hℓ, h0, map_zero]
  have hχ0 : χ ≠ 0 := by
    rintro rfl
    exact hy (by rw [← hχ, map_zero])
  have hroot : χ ∈ roots D.pinning.inclusion := by
    refine ⟨hχ0, fun hbot => hℓ0 ?_⟩
    rw [hbot] at hℓw
    exact (Submodule.mem_bot ℂ).mp hℓw
  rw [← D.pinning.isRootDatum.2.1] at hroot
  obtain ⟨a, ha⟩ := hroot
  refine ⟨D.datum.indexEquiv a, ?_⟩
  have h2 := congrFun D.datum.root_weightMap a
  simp only [Function.comp_apply] at h2
  rw [← hχ, ← ha]
  simpa using h2.symm

end PinnedDualGroup

/-- **`PinnedDualGroup.RootsStatement`.** For a pinned dual group, a nonzero cocharacter `y` of
`T_K` has a nontrivial root homomorphism for the dual torus exactly when `y` is a coroot. -/
theorem PinnedDualGroup.roots : PinnedDualGroup.RootsStatement.{u, v, w} :=
  PinnedDualGroup.roots_of_forward fun _ _ _ _ _ _ _ _ _ _ _ _ D _ hy ⟨_, hu1, hu⟩ =>
    D.mem_range_coroot_of_isDualRootHom hy hu1 hu

end Dual

end Langlands.Endoscopy.Cover
