import Langlands.Algebra.PerfectFieldWittCovector

/-! # The contravariant dual with perfect-field covector values -/

noncomputable section
set_option autoImplicit false

namespace Langlands.DieudonneCovectors.CartierDual

universe u v
variable (p : ℕ) [Fact p.Prime] (k : Type u) [Field k] [CharP k p] [PerfectRing k p]
local notation "W" => WittVector p k
local notation "σ" => WittVector.frobeniusEquiv p k
local notation "C" => WittCovector.EventuallyZero p k k
local notation "φ" => WittCovector.frobenius p k k
local notation "c" => WittCovector.coeff p k k

private theorem field_bijective : Function.Bijective φ := by
  have hb : Function.Bijective (fun a : k => a ^ p) := (frobeniusEquiv k p).bijective
  constructor
  · intro a b h
    apply WittCovector.ext p k k
    intro i
    apply hb.injective
    change c a i ^ p = c b i ^ p
    rw [← WittCovector.frobenius_coeff, ← WittCovector.frobenius_coeff, h]
  · intro a
    let r := (frobeniusEquiv k p).symm
    obtain ⟨n, hn⟩ := WittCovector.coeff_eventuallyZero p k k a
    let b : C := (WittCovector.coeffEquiv p k k).symm
      ⟨fun i => r (c a i), n, fun i hi => by simp only [hn i hi, map_zero]⟩
    refine ⟨b, WittCovector.ext p k k fun i => ?_⟩
    have he : c b i = r (c a i) := congrFun (congrArg Subtype.val
      ((WittCovector.coeffEquiv p k k).apply_symm_apply _)) i
    rw [WittCovector.frobenius_coeff, he]
    exact (frobeniusEquiv k p).apply_symm_apply _

private local instance inv₁ : RingHomInvPair (σ).toRingHom (σ).symm.toRingHom :=
  RingHomInvPair.of_ringEquiv (σ)

private local instance inv₂ : RingHomInvPair (σ).symm.toRingHom (σ).toRingHom :=
  RingHomInvPair.of_ringEquiv (σ).symm

/-- The bijective semilinear Frobenius on the coefficient module. -/
def fieldFrobenius : C ≃ₛₗ[(σ).toRingHom] C :=
  LinearEquiv.ofBijective φ (field_bijective p k)

@[simp] theorem fieldFrobenius_apply (a : C) : fieldFrobenius p k a = φ a := rfl

variable {M : Type v} [AddCommGroup M] [Module (WittVector p k) M]
local notation "D" => (M →ₗ[W] C)

/-- Frobenius on the dual precomposes with Verschiebung. -/
def dualF (V : M →ₛₗ[(σ).symm.toRingHom] M) : D →ₛₗ[(σ).toRingHom] D where
  toFun u := (φ).comp (u.comp V)
  map_add' u v := by apply LinearMap.ext; intro x; exact map_add φ _ _
  map_smul' a u := by apply LinearMap.ext; intro x; exact map_smulₛₗ φ a _

/-- Verschiebung on the dual precomposes with Frobenius. -/
def dualV (F : M →ₛₗ[(σ).toRingHom] M) : D →ₛₗ[(σ).symm.toRingHom] D where
  toFun u := (fieldFrobenius p k).symm.toLinearMap.comp (u.comp F)
  map_add' u v := by apply LinearMap.ext; intro x; exact map_add (fieldFrobenius p k).symm _ _
  map_smul' a u := by apply LinearMap.ext; intro x; exact map_smulₛₗ (fieldFrobenius p k).symm a _

variable (F : M →ₛₗ[(WittVector.frobeniusEquiv p k).toRingHom] M)
  (V : M →ₛₗ[(WittVector.frobeniusEquiv p k).symm.toRingHom] M)

theorem dualF_apply (u : D) (x : M) : dualF p k V u x = φ (u (V x)) := rfl

theorem dualV_apply (u : D) (x : M) : dualV p k F u x =
    (fieldFrobenius p k).symm (u (F x)) := rfl

theorem dualF_dualV (h : ∀ x, F (V x) = p • x) (u : D) :
    dualF p k V (dualV p k F u) = p • u := by
  apply LinearMap.ext; intro x
  change fieldFrobenius p k ((fieldFrobenius p k).symm (u (F (V x)))) = p • u x
  rw [LinearEquiv.apply_symm_apply, h, map_nsmul]

theorem dualV_dualF (h : ∀ x, V (F x) = p • x) (u : D) :
    dualV p k F (dualF p k V u) = p • u := by
  apply LinearMap.ext; intro x
  change (fieldFrobenius p k).symm (fieldFrobenius p k (u (V (F x)))) = p • u x
  rw [LinearEquiv.symm_apply_apply, h, map_nsmul]

/-- The `(i,j)` entry takes the zeroth coefficient after `i` shifts of the
functional and `j` shifts of its argument. -/
def entry (u : D) (x : M) (i j : ℕ) : k :=
  c (((dualV p k F)^[i] u) (V^[j] x)) 0

theorem entry_dualV (u : D) (x : M) (i j : ℕ) :
    entry p k F V (dualV p k F u) x i j = entry p k F V u x (i+1) j := by
  simp only [entry, Function.iterate_succ_apply]

theorem entry_V (u : D) (x : M) (i j : ℕ) :
    entry p k F V u (V x) i j = entry p k F V u x i (j+1) := by
  simp only [entry, Function.iterate_succ_apply]

variable (h : ∀ x, F (V x) = p • x) (h' : ∀ x, V (F x) = p • x)

include h h' in
theorem entry_F (u : D) (x : M) (i j : ℕ) :
    entry p k F V u (F x) i j = entry p k F V u x (i+1) j ^ p := by
  have hcomm : Function.Commute F V := fun x => (h x).trans (h' x).symm
  rw [← entry_dualV]
  unfold entry
  rw [← hcomm.iterate_right j x, ← WittCovector.frobenius_coeff]
  rw [← Function.iterate_succ_apply, Function.iterate_succ_apply', dualV_apply]
  exact (congrArg (fun z => c z 0) ((fieldFrobenius p k).apply_symm_apply _)).symm

include h h' in
theorem entry_dualF (u : D) (x : M) (i j : ℕ) :
    entry p k F V (dualF p k V u) x i j = entry p k F V u x i (j+1) ^ p := by
  have hcomm : Function.Commute (dualF p k V) (dualV p k F) := fun v =>
    (dualF_dualV p k F V h v).trans (dualV_dualF p k F V h' v).symm
  unfold entry
  rw [← hcomm.iterate_right i u, dualF_apply, WittCovector.frobenius_coeff,
    Function.iterate_succ_apply']

include h in
theorem dualV_V (u : D) (x : M) :
    dualV p k F u (V x) = WittCovector.verschiebung p k k (u x) := by
  apply (fieldFrobenius p k).injective
  rw [dualV_apply, LinearEquiv.apply_symm_apply, h, map_nsmul, fieldFrobenius_apply,
    WittCovector.frobenius_verschiebung]

include h in
theorem entry_diagonal (u : D) (x : M) (i j n : ℕ) :
    entry p k F V u x (i+n) (j+n) = c (((dualV p k F)^[i] u) (V^[j] x)) n := by
  unfold entry
  rw [add_comm i n, add_comm j n, Function.iterate_add_apply, Function.iterate_add_apply]
  suffices ∀ (v : D) (z : M) (t : ℕ),
      c (((dualV p k F)^[n] v) (V^[n] z)) t = c (v z) (t+n) by
    simpa only [zero_add] using this ((dualV p k F)^[i] u) (V^[j] x) 0
  clear i j u x
  induction n with
  | zero => intro v z t; rfl
  | succ n ih =>
    intro v z t
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', dualV_V p k F V h,
      WittCovector.verschiebung_coeff, ih, Nat.succ_add, ← add_assoc t n 1]

include h in
theorem entry_self (u : D) (x : M) (n : ℕ) : entry p k F V u x n n = c (u x) n := by
  simpa only [zero_add, Function.iterate_zero_apply] using entry_diagonal p k F V h u x 0 0 n

include h in
theorem entry_ext {u v : D} (he : ∀ x i j, entry p k F V u x i j = entry p k F V v x i j) :
    u = v := by
  apply LinearMap.ext
  intro x
  apply WittCovector.ext p k k
  intro n
  rw [← entry_self p k F V h, ← entry_self p k F V h, he]

private theorem coeff_zero (i : ℕ) : c 0 i = 0 := by
  obtain ⟨n, hn⟩ := WittCovector.coeff_eventuallyZero p k k 0
  have hz (t : ℕ) : c 0 t = c 0 (t+1) := by
    simpa only [map_zero] using WittCovector.verschiebung_coeff p k k 0 t
  suffices ∀ d, c 0 i = c 0 (i+d) from (this (n+1)).trans (hn _ (by omega))
  intro d
  induction d with
  | zero => rfl
  | succ d ih => exact ih.trans (hz (i+d))

include h h' in
theorem entry_vanish (u : D) (x : M) (n : ℕ) (hx : p ^ n • x = 0)
    (i j : ℕ) (hi : n ≤ i) (hj : n ≤ j) : entry p k F V u x i j = 0 := by
  induction n generalizing x i j with
  | zero =>
    rw [pow_zero, one_smul] at hx
    subst x
    have hv : V^[j] (0 : M) = 0 := Function.iterate_fixed (map_zero V) j
    rw [entry, hv, map_zero, coeff_zero]
  | succ n ih =>
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
    have hp : p ^ n • (F (V x)) = 0 := by rw [h, ← mul_smul, ← pow_succ, hx]
    have he := ih _ hp i j (by omega) (by omega)
    rw [entry_F p k F V h h', entry_V] at he
    exact eq_zero_of_pow_eq_zero he

end Langlands.DieudonneCovectors.CartierDual
end
