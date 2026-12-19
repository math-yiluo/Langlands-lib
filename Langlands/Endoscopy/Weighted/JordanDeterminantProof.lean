import Langlands.Endoscopy.Weighted.RootExponential
import Langlands.Endoscopy.Weighted.JordanDeterminant
import Mathlib.Analysis.Normed.Unbundled.SpectralNorm
import Mathlib.Analysis.Normed.Field.Dense
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Field.Ultra
import Mathlib.LinearAlgebra.Charpoly.BaseChange
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # The determinant comparison in Jordan descent -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open Filter Topology IsUltrametricDist Module
universe u v w

namespace JordanDeterminant

section Scalar
variable {E : Type*} [NormedField E] [IsUltrametricDist E] {p : ℕ} [hprime : Fact p.Prime]

private lemma valuation_pow (k : ℕ) :
    (p - 1) * padicValNat p (p ^ k).factorial + 1 = p ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', padicValNat_factorial_mul, mul_add, add_right_comm, ih, ← one_add_mul,
      Nat.add_sub_of_le (show 1 ≤ p from hprime.out.pos)]

private lemma norm_factorial (hp : ‖(p : E)‖ < 1) (n : ℕ) :
    ‖(n.factorial : E)‖ = ‖(p : E)‖ ^ padicValNat p n.factorial := by
  obtain ⟨e, m, hm, he⟩ := Nat.exists_eq_pow_mul_and_not_dvd
    n.factorial_ne_zero p hprime.out.ne_one
  have hm₀ : m ≠ 0 := fun h => hm (h ▸ dvd_zero p)
  rw [he, padicValNat.mul (pow_ne_zero _ hprime.out.ne_zero) hm₀,
    padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd hm, add_zero,
    Nat.cast_mul, Nat.cast_pow, norm_mul, norm_pow, norm_natCast_eq_one_of_not_dvd hp hm, mul_one]

private lemma norm_eq_one {x : E} (h : ‖x - 1‖ < 1) : ‖x‖ = 1 := by
  have hn : ‖x - 1‖ < ‖(1 : E)‖ := by simpa using h
  simpa [max_eq_right h.le] using norm_add_eq_max_of_norm_ne_norm hn.ne

private lemma slope_unit [CharZero E] [CompleteSpace E] (hp : ‖(p : E)‖ < 1) {x y : E}
    (hs : HasSum (fun n : ℕ => x ^ n / ((n+1).factorial : E)) y) : ‖y‖ = 1 := by
  have hx : x ∈ rootExpDisk p E := by
    by_contra! h
    have hle : ‖(p : E)‖ ≤ ‖x‖ ^ (p - 1) := not_lt.mp h
    have ht := hs.summable.tendsto_atTop_zero.norm
    rw [norm_zero] at ht
    have hf := ht.eventually (gt_mem_nhds zero_lt_one)
    obtain ⟨N, hN⟩ := eventually_atTop.1 hf
    obtain ⟨k, hk⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hprime.out.one_lt).eventually
      (eventually_ge_atTop (N + 1))).exists
    have hh := hN (p ^ k - 1) (Nat.le_sub_one_of_lt hk)
    change ‖x ^ (p ^ k - 1) / (((p ^ k - 1 + 1).factorial) : E)‖ < 1 at hh
    rw [Nat.sub_add_cancel (pow_pos hprime.out.pos k), norm_div, norm_pow, norm_factorial hp,
      div_lt_one (pow_pos (norm_pos_iff.mpr (Nat.cast_ne_zero.mpr hprime.out.ne_zero)) _)] at hh
    have hv := valuation_pow (p := p) k
    rw [show p ^ k - 1 = (p - 1) * padicValNat p (p ^ k).factorial by omega, pow_mul] at hh
    exact (not_le.mpr hh) (pow_le_pow_left₀ (norm_nonneg _) hle _)
  rw [hs.unique (hasSum_rootExpSlope hp hx)]
  exact norm_eq_one (norm_rootExpSlope_sub_one_lt hp hx)

private lemma close_pow {x : E} (h : ‖x - 1‖ < 1) (n : ℕ) : ‖x ^ n - 1‖ < 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, show x ^ n * x - 1 = (x ^ n - 1) * x + (x - 1) by ring]
    apply lt_of_le_of_lt (norm_add_le_max _ _) (max_lt _ h)
    rwa [norm_mul, norm_eq_one h, mul_one]

private lemma torsion_close (hp : ‖(p : E)‖ < 1) {m : ℕ} (hm : p.Coprime m)
    {z : E} (hz : z ^ m = 1) (hc : ‖z - 1‖ < 1) : z = 1 := by
  by_contra h
  have hg : ∑ i ∈ Finset.range m, z ^ i = 0 := by
    apply (mul_eq_zero.mp _).resolve_right (sub_ne_zero.mpr h)
    rw [geom_sum_mul, hz, sub_self]
  obtain ⟨i, _, hi⟩ := exists_norm_finsetSum_le (Finset.range m) (fun j => z ^ j - 1)
  rw [Finset.sum_sub_distrib, hg, zero_sub, norm_neg, Finset.sum_const, Finset.card_range,
    nsmul_one, norm_natCast_eq_one_of_not_dvd hp (hprime.out.coprime_iff_not_dvd.mp hm)] at hi
  exact (not_lt.mpr hi) (close_pow hc i)

private lemma moving_unit (hp : ‖(p : E)‖ < 1) {m : ℕ} (hm₀ : 0 < m) (hm : p.Coprime m)
    {u z : E} (hz : z ^ m = 1) (hne : z ≠ 1)
    (hu : Tendsto (fun n : ℕ => u ^ (p ^ n)) atTop (𝓝 1)) : ‖1 - u * z‖ = 1 := by
  obtain ⟨n, hn⟩ := (hu.eventually (Metric.ball_mem_nhds _ zero_lt_one)).exists
  rw [dist_eq_norm] at hn
  have hu₁ : ‖u‖ = 1 := by
    apply (pow_eq_one_iff_of_nonneg (norm_nonneg _) (pow_ne_zero n hprime.out.ne_zero)).mp
    rw [← norm_pow, norm_eq_one hn]
  have hz₁ : ‖z‖ = 1 := by
    apply (pow_eq_one_iff_of_nonneg (norm_nonneg _) hm₀.ne').mp
    rw [← norm_pow, hz, norm_one]
  apply le_antisymm
  · rw [sub_eq_add_neg]
    simpa [hu₁, hz₁] using norm_add_le_max (1 : E) (-(u * z))
  apply not_lt.mp
  intro h
  rw [norm_sub_rev] at h
  have ht := close_pow h (p ^ n)
  rw [mul_pow] at ht
  have hclose : ‖z ^ (p ^ n) - 1‖ < 1 := by
    rw [show z ^ (p ^ n) - 1 = u ^ (p ^ n) * z ^ (p ^ n) - 1 +
      (-(u ^ (p ^ n) - 1)) * z ^ (p ^ n) by ring]
    apply lt_of_le_of_lt (norm_add_le_max _ _) (max_lt ht _)
    rwa [norm_mul, norm_neg, norm_pow, hz₁, one_pow, mul_one]
  have hz' := torsion_close hp hm (by rw [← pow_mul, mul_comm, pow_mul, hz, one_pow]) hclose
  have hd := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hz') (orderOf_dvd_of_pow_eq_one hz)
  rw [(hm.pow_left n).gcd_eq_one] at hd
  exact hne (orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one hd))

end Scalar

section Eigen
variable {E : Type*} [NormedField E] [IsAlgClosed E]
  {V : Type*} [AddCommGroup V] [Module E V] [FiniteDimensional E V]

private lemma common_vector {S A : End E V} (hc : Commute S A) {y : E}
    (hy : S.HasEigenvalue y) : ∃ x : E, ∃ v : V, S.HasEigenvector y v ∧ A.HasEigenvector x v := by
  have hr : ∀ v ∈ S.eigenspace y, A v ∈ S.eigenspace y := by
    intro v hv
    rw [End.mem_eigenspace_iff, ← End.mul_apply, hc.eq, End.mul_apply,
      End.mem_eigenspace_iff.mp hv, map_smul]
  let : Nontrivial (S.eigenspace y) := Submodule.nontrivial_iff_ne_bot.mpr hy
  obtain ⟨x, hx⟩ := End.exists_eigenvalue (A.restrict hr)
  obtain ⟨v, hv⟩ := hx.exists_hasEigenvector
  have hn : (v : V) ≠ 0 := fun h => hv.2 (Subtype.ext h)
  exact ⟨x, v, ⟨v.property, hn⟩, End.mem_eigenspace_iff.mpr
    (congrArg Subtype.val hv.apply_eq_smul), hn⟩

private lemma det_unit_of_eigenvalue (S : End E V) (h : ∀ y, S.HasEigenvalue y → ‖y‖ = 1) :
    ‖LinearMap.det S‖ = 1 := by
  rw [End.det_eq_prod_roots_charpoly_of_splits (IsAlgClosed.splits _)]
  have hu : ∀ y ∈ S.charpoly.roots, ‖y‖ = 1 := fun y hy => h y
    ((S.hasEigenvalue_iff_isRoot_charpoly _).mpr ((Polynomial.mem_roots S.charpoly_monic.ne_zero).mp hy))
  generalize S.charpoly.roots = t at hu ⊢
  induction t using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    rw [Multiset.prod_cons, norm_mul, hu a (by simp), ih (fun y hy => hu y (by simp [hy])), one_mul]

end Eigen

open scoped TensorProduct

section BaseChange
variable {F : Type u} [NontriviallyNormedField F] [CharZero F] [CompleteSpace F]
  [IsUltrametricDist F] {V : Type v} [AddCommGroup V] [Module F V] [FiniteDimensional F V]

private lemma det_unit (S : End F V)
    (h : ∀ (E : Type u) [NormedField E] [NormedAlgebra F E] [CharZero E] [CompleteSpace E]
      [IsUltrametricDist E] [IsAlgClosed E] (y : E), End.HasEigenvalue (S.baseChange E) y → ‖y‖ = 1) :
    ‖LinearMap.det S‖ = 1 := by
  let L := AlgebraicClosure F
  let := spectralNorm.nontriviallyNormedField F L
  let := spectralNorm.normedAlgebra F L
  let : IsUltrametricDist L := isUltrametricDist_of_isNonarchimedean_norm
    (isNonarchimedean_spectralNorm (K := F) (L := L))
  let E := UniformSpace.Completion L
  let : IsUltrametricDist E := by
    apply isUltrametricDist_iff_forall_norm_natCast_le_one.mpr
    intro m
    rw [← map_natCast (algebraMap L E), norm_algebraMap']
    exact norm_natCast_le_one _ _
  obtain ⟨x, hx⟩ := NormedField.exists_one_lt_norm L
  let : NontriviallyNormedField E :=
    { (inferInstance : NormedField E) with
      non_trivial := ⟨algebraMap L E x, by rwa [norm_algebraMap']⟩ }
  let : CharZero E := charZero_of_injective_algebraMap (algebraMap L E).injective
  let : IsAlgClosed E := IsAlgClosed.of_denseRange (K := L) (L := E)
    UniformSpace.Completion.denseRange_coe
  rw [← norm_algebraMap' E, ← LinearMap.det_baseChange]
  exact det_unit_of_eigenvalue _ (h E)

end BaseChange

section Tests
variable {F : Type u} [NontriviallyNormedField F]
  {V : Type v} [AddCommGroup V] [Module F V]
  {E : Type u} [NormedField E] [NormedAlgebra F E]

private lemma slope_test {A S : End F V}
    (hs : ∀ (x : V) (l : V →ₗ[F] E),
      HasSum (fun n : ℕ => l ((A ^ n) x) / ((n+1).factorial : E)) (l (S x)))
    (x : E ⊗[F] V) (l : E ⊗[F] V →ₗ[E] E) :
    HasSum (fun n : ℕ => l ((A.baseChange E ^ n) x) / ((n+1).factorial : E))
      (l (S.baseChange E x)) := by
  induction x using TensorProduct.inductionOn with
  | tmul a v =>
    simp only [← LinearMap.baseChange_pow, LinearMap.baseChange_tmul]
    exact hs v ((l.restrictScalars F).comp (TensorProduct.mk F E V a))
  | add x y hx hy => simpa only [map_add, add_div] using hx.add hy

private lemma powers_test {U : End F V} {p : ℕ}
    (hu : ∀ (x : V) (l : V →ₗ[F] E),
      Tendsto (fun n : ℕ => l ((U ^ (p ^ n)) x)) atTop (𝓝 (l x)))
    (x : E ⊗[F] V) (l : E ⊗[F] V →ₗ[E] E) :
    Tendsto (fun n : ℕ => l ((U.baseChange E ^ (p ^ n)) x)) atTop (𝓝 (l x)) := by
  induction x using TensorProduct.inductionOn with
  | tmul a v =>
    simp only [← LinearMap.baseChange_pow, LinearMap.baseChange_tmul]
    exact hu v ((l.restrictScalars F).comp (TensorProduct.mk F E V a))
  | add x y hx hy => simpa only [map_add] using hx.add hy

end Tests

section Units
variable {F : Type u} [NontriviallyNormedField F] [CharZero F] [CompleteSpace F]
  [IsUltrametricDist F] {V : Type v} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
  {p : ℕ} [hprime : Fact p.Prime]

private lemma slope_det (hp : ‖(p : F)‖ < 1) {A S : End F V}
    (hs : ∀ (E : Type u) [NormedField E] [NormedAlgebra F E] (x : V) (l : V →ₗ[F] E),
      HasSum (fun n : ℕ => l ((A ^ n) x) / ((n+1).factorial : E)) (l (S x))) :
    ‖LinearMap.det S‖ = 1 := by
  have hc : Commute S A := by
    apply LinearMap.ext
    intro v
    apply sub_eq_zero.mp
    rw [← forall_dual_apply_eq_zero_iff F]
    intro l
    rw [map_sub, sub_eq_zero, End.mul_apply, End.mul_apply]
    refine (hs F (A v) l).unique ?_
    simpa only [LinearMap.comp_apply, ← End.mul_apply, ← pow_succ, ← pow_succ'] using
      hs F v (l.comp A)
  apply det_unit
  intro E _ _ _ _ _ _ y hy
  have hp' : ‖(p : E)‖ < 1 := by rwa [← map_natCast (algebraMap F E), norm_algebraMap']
  obtain ⟨x, v, hv, hw⟩ := common_vector (hc.map (End.baseChangeHom F E V)) hy
  obtain ⟨l, hl⟩ := Projective.exists_dual_eq_one E hv.2
  apply slope_unit hp' (x := x)
  have h := slope_test (hs E) v l
  change End.HasEigenvector (S.baseChange E) y v at hv
  change End.HasEigenvector (A.baseChange E) x v at hw
  simpa only [hw.pow_apply, hv.apply_eq_smul, map_smul, hl, smul_eq_mul, mul_one] using h

private lemma moving_det (hp : ‖(p : F)‖ < 1) {m : ℕ} (hm₀ : 0 < m) (hm : p.Coprime m)
    {T U : End F V} (ht : T ^ m = 1) (hg : ∑ i ∈ Finset.range m, T ^ i = 0)
    (hc : Commute T U)
    (hu : ∀ (E : Type u) [NormedField E] [NormedAlgebra F E] (x : V) (l : V →ₗ[F] E),
      Tendsto (fun n : ℕ => l ((U ^ (p ^ n)) x)) atTop (𝓝 (l x))) :
    ‖LinearMap.det (1 - U * T)‖ = 1 := by
  apply det_unit
  intro E _ _ _ _ _ _ y hy
  let b := End.baseChangeHom F E V
  have hp' : ‖(p : E)‖ < 1 := by rwa [← map_natCast (algebraMap F E), norm_algebraMap']
  have ht' : b T ^ m = 1 := by rw [← map_pow, ht, map_one]
  have hg' : ∑ i ∈ Finset.range m, b T ^ i = 0 := by
    simpa only [map_sum, map_pow, map_zero] using congrArg b hg
  change End.HasEigenvalue (b (1 - U * T)) y at hy
  rw [map_sub, map_one, map_mul] at hy
  obtain ⟨z, v, hv, hw⟩ := common_vector
    ((Commute.one_left (b T)).sub_left ((hc.symm.map b).mul_left (Commute.refl _))) hy
  obtain ⟨l, hl⟩ := Projective.exists_dual_eq_one E hv.2
  have hz : z ^ m = 1 := by
    simpa [ht', hl] using (congrArg l (hw.pow_apply m)).symm
  have hn : z ≠ 0 := by intro h; rw [h, zero_pow hm₀.ne'] at hz; exact zero_ne_one hz
  have hne : z ≠ 1 := by
    intro h
    have h0 := congrArg (fun f : End E (E ⊗[F] V) => l (f v)) hg'
    simp [LinearMap.sum_apply, hw.pow_apply, h, hl, hm₀.ne'] at h0
  let u := (1 - y) / z
  have he : End.HasEigenvector (U.baseChange E) u v := by
    refine ⟨End.mem_eigenspace_iff.mpr ?_, hv.2⟩
    change b U v = u • v
    have h := hv.apply_eq_smul
    rw [LinearMap.sub_apply, End.one_apply, End.mul_apply, hw.apply_eq_smul, map_smul] at h
    apply (smul_right_injective _ hn)
    change z • b U v = z • u • v
    rw [smul_smul, show z * u = 1 - y by exact mul_div_cancel₀ _ hn,
      sub_smul, one_smul]
    rw [← h, sub_sub_cancel]
  have hu' : Tendsto (fun n : ℕ => u ^ (p ^ n)) atTop (𝓝 1) := by
    simpa only [he.pow_apply, map_smul, hl, smul_eq_mul, mul_one] using powers_test (hu E) v l
  rw [show y = 1 - u * z by rw [show u * z = 1 - y from div_mul_cancel₀ _ hn, sub_sub_cancel]]
  exact moving_unit hp' hm₀ hm hz hne hu'

end Units

section Fixed
variable {F : Type u} [NontriviallyNormedField F] {V : Type v} [AddCommGroup V] [Module F V]

private def induced (A : End F V) : End F (V ⧸ A.ker) :=
  A.ker.mapQ A.ker A (by
    intro x hx
    change A x ∈ A.ker
    rw [LinearMap.mem_ker.mp hx]
    exact Submodule.zero_mem _)

private lemma induced_apply (A : End F V) (x : V) :
    induced A (A.ker.mkQ x) = A.ker.mkQ (A x) := rfl

private lemma induced_pow (A : End F V) (x : V) (n : ℕ) :
    (induced A ^ n) (A.ker.mkQ x) = A.ker.mkQ ((A ^ n) x) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', pow_succ' A, End.mul_apply, ih, induced_apply, End.mul_apply]

private lemma injective_of_unit [FiniteDimensional F V] {S : End F V}
    (hs : ‖LinearMap.det S‖ = 1) : Function.Injective S := by
  apply LinearMap.ker_eq_bot.mp
  by_contra h
  rw [LinearMap.det_eq_zero_iff_ker_ne_bot.mpr h, norm_zero] at hs
  exact zero_ne_one hs

variable [CharZero F] [CompleteSpace F] [IsUltrametricDist F] [FiniteDimensional F V]
  {p : ℕ} [Fact p.Prime]

private lemma fixed (hp : ‖(p : F)‖ < 1) {A B : End F V}
    (he : ∀ (E : Type u) [NormedField E] [NormedAlgebra F E] (x : V) (l : V →ₗ[F] E),
      HasSum (fun n : ℕ => l ((A ^ n) x) / (n.factorial : E)) (l (B x))) :
    (∀ x, (1 - B) x = 0 ↔ x ∈ A.ker) ∧
    ∃ C : End F (V ⧸ A.ker), (∀ x, C (A.ker.mkQ x) = A.ker.mkQ ((1 - B) x)) ∧
      ‖LinearMap.det C‖ = ‖detModuloKernel A‖ := by
  let D := B - 1
  have hd (E : Type u) [NormedField E] [NormedAlgebra F E] (x : V) (l : V →ₗ[F] E) :
      HasSum (fun n : ℕ => l (A ((A ^ n) x)) / ((n+1).factorial : E)) (l (D x)) := by
    have ht := he E x l
    have ht' : HasSum (fun n : ℕ => l ((A ^ (n+1)) x) / ((n+1).factorial : E))
        (l (B x) - l x) := by
      rw [hasSum_nat_add_iff (f := fun n : ℕ => l ((A ^ n) x) / (n.factorial : E)) 1]
      simpa using ht
    simpa only [D, LinearMap.sub_apply, End.one_apply, map_sub, pow_succ', End.mul_apply] using ht'
  have hk : A.ker ≤ D.ker := by
    intro x hx
    rw [LinearMap.mem_ker, ← forall_dual_apply_eq_zero_iff F]
    intro l
    apply (hd F x l).unique
    have hz (n : ℕ) : A ((A ^ n) x) = 0 := by
      rw [← End.mul_apply, ← pow_succ', pow_succ, End.mul_apply, LinearMap.mem_ker.mp hx, map_zero]
    simp [hz]
  let a := A.ker.liftQ A le_rfl
  have ha : a.ker = ⊥ := A.ker.ker_liftQ_eq_bot A le_rfl le_rfl
  obtain ⟨r, hr⟩ := a.exists_leftInverse_of_injective ha
  have hr' (x : V) : r (A x) = A.ker.mkQ x := LinearMap.congr_fun hr (A.ker.mkQ x)
  let S := r.comp (A.ker.liftQ D hk)
  have hs (E : Type u) [NormedField E] [NormedAlgebra F E] (q : V ⧸ A.ker)
      (l : V ⧸ A.ker →ₗ[F] E) :
      HasSum (fun n : ℕ => l ((induced A ^ n) q) / ((n+1).factorial : E)) (l (S q)) := by
    obtain ⟨x, rfl⟩ := A.ker.mkQ_surjective q
    change HasSum _ (l (r (D x)))
    simpa only [LinearMap.comp_apply, hr', induced_pow] using hd E x (l.comp r)
  have hu := slope_det hp hs
  have hf (x : V) : D x = a (S (A.ker.mkQ x)) := by
    apply sub_eq_zero.mp
    rw [← forall_dual_apply_eq_zero_iff F]
    intro l
    rw [map_sub, sub_eq_zero]
    apply (hd F x l).unique
    have := hs F (A.ker.mkQ x) (l.comp a)
    simp only [induced_pow] at this
    exact this
  constructor
  · intro x
    rw [show 1 - B = -D from (neg_sub _ _).symm, LinearMap.neg_apply, neg_eq_zero, hf,
      map_eq_zero_iff a (LinearMap.ker_eq_bot.mp ha), map_eq_zero_iff S (injective_of_unit hu),
      Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  · refine ⟨induced A * ((-1 : F) • S), ?_, ?_⟩
    · intro x
      rw [show 1 - B = -D from (neg_sub _ _).symm, LinearMap.neg_apply, hf, map_neg,
        End.mul_apply, LinearMap.smul_apply, neg_smul, one_smul, map_neg]
      obtain ⟨z, hz⟩ := A.ker.mkQ_surjective (S (A.ker.mkQ x))
      rw [← hz]
      rfl
    · change ‖LinearMap.det _‖ = ‖LinearMap.det (induced A)‖
      rw [map_mul, LinearMap.det_smul, norm_mul, norm_mul, norm_pow, norm_neg, norm_one,
        one_pow, hu, one_mul, mul_one]

end Fixed

section Moving
variable {F : Type u} [NontriviallyNormedField F] [CharZero F] [CompleteSpace F]
  [IsUltrametricDist F] {V : Type v} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
  {p : ℕ} [Fact p.Prime]

private lemma moving (hp : ‖(p : F)‖ < 1) {T U : End F V}
    (ht : ∃ m : ℕ, 0 < m ∧ p.Coprime m ∧ T ^ m = 1) (hc : Commute T U)
    (hu : ∀ (E : Type u) [NormedField E] [NormedAlgebra F E] (x : V) (l : V →ₗ[F] E),
      Tendsto (fun n : ℕ => l ((U ^ (p ^ n)) x)) atTop (𝓝 (l x)))
    (P : Submodule F V) (hP : P = LinearMap.ker (1 - T)) :
    ∃ M : End F (V ⧸ P), (∀ x, M (P.mkQ x) = P.mkQ ((1 - U * T) x)) ∧
      ‖LinearMap.det M‖ = 1 := by
  obtain ⟨m, hm₀, hm, ht⟩ := ht
  have hfix (x : V) : x ∈ P ↔ x = T x := by
    rw [hP, LinearMap.mem_ker, LinearMap.sub_apply, End.one_apply, sub_eq_zero]
  have hT : P ≤ P.comap T := fun x hx => (hfix _).mpr (congrArg T ((hfix x).mp hx))
  have hU : P ≤ P.comap U := by
    intro x hx
    apply (hfix _).mpr
    rw [← End.mul_apply, hc.eq, End.mul_apply, ← (hfix x).mp hx]
  let t := P.mapQ P T hT
  let u := P.mapQ P U hU
  have htq (x : V) : t (P.mkQ x) = P.mkQ (T x) := rfl
  have huq (x : V) : u (P.mkQ x) = P.mkQ (U x) := rfl
  have hpow {H : End F V} (h : P ≤ P.comap H) (x : V) (n : ℕ) :
      (P.mapQ P H h ^ n) (P.mkQ x) = P.mkQ ((H ^ n) x) := by
    rw [← P.mapQ_pow h]
    rfl
  refine ⟨1 - u * t, fun x => ?_, moving_det hp hm₀ hm ?_ ?_ ?_ ?_⟩
  · rw [LinearMap.sub_apply, End.one_apply, End.mul_apply, htq, huq,
      LinearMap.sub_apply, End.one_apply, End.mul_apply, map_sub]
  · apply LinearMap.ext
    intro q
    obtain ⟨x, rfl⟩ := P.mkQ_surjective q
    rw [hpow hT, ht]
    rfl
  · apply LinearMap.ext
    intro q
    obtain ⟨x, rfl⟩ := P.mkQ_surjective q
    simp only [LinearMap.sum_apply, t, hpow, ← map_sum, LinearMap.zero_apply]
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, hP, LinearMap.mem_ker,
      ← LinearMap.sum_apply, ← End.mul_apply, show 1 - T = -(T - 1) from (neg_sub _ _).symm,
      neg_mul, mul_geom_sum, ht, sub_self, neg_zero, LinearMap.zero_apply]
  · apply LinearMap.ext
    intro q
    obtain ⟨x, rfl⟩ := P.mkQ_surjective q
    rw [End.mul_apply, End.mul_apply, huq, htq, htq, huq, ← End.mul_apply, hc.eq, End.mul_apply]
  · intro E _ _ q l
    obtain ⟨x, rfl⟩ := P.mkQ_surjective q
    simpa only [u, hpow, LinearMap.comp_apply] using hu E x (l.comp P.mkQ)

end Moving

section Assemble
variable {F : Type u} [NontriviallyNormedField F]
  {V : Type v} [AddCommGroup V] [Module F V]
  {W : Type w} [AddCommGroup W] [Module F W]

private lemma det_equiv (e : W ≃ₗ[F] V) (A : End F W) (D : End F V)
    (h : ∀ x, e (A x) = D (e x)) : LinearMap.det A = LinearMap.det D := by
  rw [← LinearMap.det_conj A e]
  congr 1
  apply LinearMap.ext
  intro x
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, h, LinearEquiv.apply_symm_apply]

variable [FiniteDimensional F V] [FiniteDimensional F W]

private lemma assemble {D : End F V} {A H : End F W} {i : W →ₗ[F] V}
    (hi : Function.Injective i) (hD : ∀ x, D (i x) = i (H x))
    (hk : ∀ x, H x = 0 ↔ x ∈ A.ker)
    (C : End F (W ⧸ A.ker)) (hC : ∀ x, C (A.ker.mkQ x) = A.ker.mkQ (H x))
    (hcd : ‖LinearMap.det C‖ = ‖detModuloKernel A‖)
    (M : End F (V ⧸ i.range)) (hM : ∀ x, M (i.range.mkQ x) = i.range.mkQ (D x))
    (hmd : ‖LinearMap.det M‖ = 1) :
    D.ker = A.ker.map i ∧ ‖detModuloKernel D‖ = ‖detModuloKernel A‖ := by
  have hle : D.ker ≤ i.range := by
    intro x hx
    rw [← Submodule.Quotient.mk_eq_zero]
    apply injective_of_unit hmd
    change M (i.range.mkQ x) = M 0
    rw [hM, LinearMap.mem_ker.mp hx, map_zero, map_zero]
  have hki (x : W) : i x ∈ D.ker ↔ x ∈ A.ker := by
    rw [LinearMap.mem_ker, hD, map_eq_zero_iff i hi, hk]
  refine ⟨le_antisymm (fun x hx => ?_) (fun x hx => ?_), ?_⟩
  · obtain ⟨y, rfl⟩ := hle hx
    exact ⟨y, (hki y).mp hx, rfl⟩
  · obtain ⟨y, hy, rfl⟩ := hx
    exact (hki y).mpr hy
  let P := i.range.map D.ker.mkQ
  have hp : P ≤ P.comap (induced D) := by
    rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨i (H x), ⟨H x, rfl⟩, by rw [induced_apply, hD]⟩
  let j := A.ker.mapQ D.ker i (fun x hx => (hki x).mpr hx)
  have hj (x : W) : j (A.ker.mkQ x) = D.ker.mkQ (i x) := rfl
  have hjp (q : W ⧸ A.ker) : j q ∈ P := by
    obtain ⟨x, rfl⟩ := A.ker.mkQ_surjective q
    exact ⟨i x, ⟨x, rfl⟩, rfl⟩
  let k := j.codRestrict P hjp
  have hkb : Function.Bijective k := by
    constructor
    · apply LinearMap.ker_eq_bot.mp
      rw [eq_bot_iff]
      intro q hq
      obtain ⟨x, rfl⟩ := A.ker.mkQ_surjective q
      have he : D.ker.mkQ (i x) = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hq)
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, hki] at he
      exact (Submodule.Quotient.mk_eq_zero A.ker).mpr he
    · rintro ⟨_, _, ⟨x, rfl⟩, rfl⟩
      exact ⟨A.ker.mkQ x, rfl⟩
  have h₁ : LinearMap.det ((induced D).restrict hp) = LinearMap.det C := by
    symm
    apply det_equiv (LinearEquiv.ofBijective k hkb)
    intro q
    obtain ⟨x, rfl⟩ := A.ker.mkQ_surjective q
    apply Subtype.ext
    change j (C (A.ker.mkQ x)) = induced D (j (A.ker.mkQ x))
    rw [hC, hj, hj, induced_apply, hD]
  have h₂ : LinearMap.det (P.mapQ P (induced D) hp) = LinearMap.det M := by
    apply det_equiv (Submodule.quotientQuotientEquivQuotient D.ker i.range hle)
    intro q
    obtain ⟨y, rfl⟩ := P.mkQ_surjective q
    obtain ⟨x, rfl⟩ := D.ker.mkQ_surjective y
    exact (hM x).symm
  change ‖LinearMap.det (induced D)‖ = _
  rw [LinearMap.det_eq_det_mul_det P _ hp, h₁, h₂, norm_mul, hcd, hmd, mul_one]

end Assemble
end JordanDeterminant

open JordanDeterminant in
/-- Kernel and absolute determinant comparison for the commuting Jordan factors. -/
theorem jordanDeterminant : JordanDeterminantStatement.{u,v,w} := by
  intro F _ _ _ _ p hprime hp V _ _ _ W _ _ _ T U i A B ht hc hi hr hb hu he
  let : Fact p.Prime := ⟨hprime⟩
  obtain ⟨hk, C, hC, hcd⟩ := fixed hp he
  obtain ⟨M, hM, hmd⟩ := moving hp ht hc hu i.range hr
  refine assemble hi (fun x => ?_) hk C hC hcd M hM hmd
  have h : i x ∈ LinearMap.ker (1 - T) := hr ▸ LinearMap.mem_range_self i x
  rw [LinearMap.mem_ker, LinearMap.sub_apply, End.one_apply, sub_eq_zero] at h
  rw [LinearMap.sub_apply, End.one_apply, End.mul_apply, ← h, hb,
    LinearMap.sub_apply, End.one_apply, map_sub]

end Langlands.Endoscopy.Weighted
