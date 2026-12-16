import Langlands.Ngo.Local.TameQuotient
import Mathlib.Data.ZMod.Units
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Topology.LocallyConstant.Basic
import WeilConjectures.FieldTheory.TameLaurentSeries

/-! # A tame generator with prescribed rotation on the geometric disc -/

set_option autoImplicit false
noncomputable section

universe u

namespace Langlands.Ngo.Local

open Polynomial

variable {k : Type u} [Field k] {m n d : ℕ}

private lemma level_pos (hn : (n : k) ≠ 0) : 0 < n :=
  Nat.pos_of_ne_zero fun h => hn (by rw [h, Nat.cast_zero])

/-- Lift the exponent of a primitive root through reduction on units. -/
private lemma lift_primitive [IsAlgClosed k] (hn : (n : k) ≠ 0) (hm : m ∣ n)
    {ζ : k} (hζ : IsPrimitiveRoot ζ m) :
    ∃ ξ : k, IsPrimitiveRoot ξ n ∧ ξ ^ (n / m) = ζ := by
  let : NeZero (n : k) := ⟨hn⟩
  let : NeZero n := ⟨(level_pos hn).ne'⟩
  let : NeZero m := ⟨ne_zero_of_dvd_ne_zero (level_pos hn).ne' hm⟩
  obtain ⟨ω, hω⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot k n
  have hωm : IsPrimitiveRoot (ω ^ (n / m)) m :=
    hω.pow (level_pos hn) (Nat.div_mul_cancel hm).symm
  obtain ⟨a, -, ha, haζ⟩ := hωm.isPrimitiveRoot_iff.mp hζ
  obtain ⟨b, hb⟩ := ZMod.unitsMap_surjective hm (ZMod.unitOfCoprime a ha)
  have he : b.val.val ≡ a [MOD m] := by
    rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_val, ← ZMod.unitsMap_val hm, hb,
      ZMod.coe_unitOfCoprime]
  refine ⟨ω ^ b.val.val, hω.pow_of_coprime _ (ZMod.val_coe_unit_coprime b), ?_⟩
  rw [← pow_mul, mul_comm, pow_mul, pow_eq_pow_of_modEq he hωm.pow_eq_one, haζ]

private lemma radical_exists (hn : (n : k) ≠ 0) (a : GeometricClosure k) :
    ∃ x : GeometricClosure k, x ^ n = a := by
  let : IsSepClosed (GeometricClosure k) := IsSepClosure.sep_closed (LaurentSeries k)
  let : NeZero (n : GeometricClosure k) := ⟨by
    rw [← map_natCast (constantMap k)]
    exact (_root_.map_ne_zero (constantMap k)).mpr hn⟩
  exact IsSepClosed.exists_pow_nat_eq a n

private lemma parameter_ne : parameter k ≠ 0 := by
  unfold parameter
  apply (_root_.map_ne_zero _).mpr
  exact (map_ne_zero_iff _ (IsFractionRing.injective (PowerSeries k) (LaurentSeries k))).mpr
    PowerSeries.X_ne_zero

/-- The powers of the given rotation act transitively on the radicals of this level. -/
private lemma radical_orbit (hn : (n : k) ≠ 0) {ζ : k} (hζ : IsPrimitiveRoot ζ n)
    {x y : GeometricClosure k} (hx : x ^ n = parameter k) (hy : y ^ n = parameter k) :
    ∃ i : ℕ, constantMap k ζ ^ i * x = y := by
  let : NeZero n := ⟨(level_pos hn).ne'⟩
  have hx0 : x ≠ 0 := by
    intro he
    apply parameter_ne (k := k)
    rw [← hx, he, zero_pow (NeZero.ne n)]
  have hratio : (y / x) ^ n = 1 := by rw [div_pow, hx, hy, div_self parameter_ne]
  obtain ⟨i, -, hi⟩ := (hζ.map_of_injective (constantMap k).injective).eq_pow_of_pow_eq_one hratio
  exact ⟨i, (eq_div_iff hx0).mp hi⟩

private lemma map_constant (σ : Inertia k) (ζ : k) : σ (constantMap k ζ) = constantMap k ζ :=
  σ.commutes _

/-- A rotation on one radical determines the automorphism's action on the full fibre. -/
private lemma acts_of_one (hn : (n : k) ≠ 0) {ζ : k} (hζ : IsPrimitiveRoot ζ n)
    {x : GeometricClosure k} (hx : x ^ n = parameter k) {σ : Inertia k} {c : k}
    (hs : σ x = constantMap k c * x) : ActsBy k σ n c := by
  intro y hy
  obtain ⟨i, rfl⟩ := radical_orbit hn hζ hx hy
  rw [map_mul, map_pow, map_constant, hs, mul_left_comm]

/-- Eisenstein irreducibility realizes any primitive rotation at one level. -/
private lemma exists_rotation (hn : (n : k) ≠ 0) {ζ : k} (hζ : IsPrimitiveRoot ζ n) :
    ∃ σ : Inertia k, ActsBy k σ n ζ := by
  obtain ⟨x, hx⟩ := radical_exists hn (parameter k)
  let t := algebraMap (PowerSeries k) (LaurentSeries k) PowerSeries.X
  have hroot {y : GeometricClosure k} (hy : y ^ n = parameter k) :
      aeval y (X ^ n - C t) = 0 := by
    rw [map_sub, map_pow, aeval_X, aeval_C, sub_eq_zero]
    exact hy
  have hmin := minpoly.eq_of_irreducible_of_monic
    (PowerSeries.irreducible_X_pow_sub_C_X_of_ne_zero (K := k) (F := LaurentSeries k)
      (level_pos hn).ne') (hroot hx) (monic_X_pow_sub_C _ (level_pos hn).ne')
  have hy : (constantMap k ζ * x) ^ n = parameter k := by
    rw [mul_pow, ← map_pow, hζ.pow_eq_one, map_one, one_mul, hx]
  obtain ⟨σ, hσ⟩ := minpoly.exists_algEquiv_of_root'
    (Algebra.IsAlgebraic.isAlgebraic (R := LaurentSeries k) x) (hmin ▸ hroot hy)
  exact ⟨σ, acts_of_one hn hζ hx hσ⟩

/-- Lift a radical at a divisor to one at the original level. -/
private lemma lift_radical (hn : (n : k) ≠ 0) (hd : d ∣ n)
    {x : GeometricClosure k} (hx : x ^ d = parameter k) :
    ∃ y : GeometricClosure k, y ^ n = parameter k ∧ y ^ (n / d) = x := by
  obtain ⟨y, hy⟩ := radical_exists
    (ne_zero_of_dvd_ne_zero hn (Nat.cast_dvd_cast (Nat.div_dvd_of_dvd hd))) x
  refine ⟨y, ?_, hy⟩
  calc
    y ^ n = (y ^ (n / d)) ^ d := by rw [← pow_mul, Nat.div_mul_cancel hd]
    _ = parameter k := by rw [hy, hx]

/-- Restriction to a divisor raises the multiplier to the relative degree. -/
private lemma restrict_rotation (hn : (n : k) ≠ 0) (hd : d ∣ n)
    {σ : Inertia k} {ζ : k} (hσ : ActsBy k σ n ζ) : ActsBy k σ d (ζ ^ (n / d)) := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := lift_radical hn hd hx
  rw [map_pow, hσ y hy, mul_pow, map_pow]

private lemma pow_rotation {σ : Inertia k} {ζ : k} (hσ : ActsBy k σ n ζ) (i : ℕ) :
    ActsBy k (σ ^ i) n (ζ ^ i) := by
  intro x hx
  induction i with
  | zero => rw [pow_zero, pow_zero, map_one, one_mul]; rfl
  | succ i ih =>
    rw [pow_succ, AlgEquiv.mul_apply, hσ x hx, map_mul, map_constant, ih, pow_succ,
      map_mul, mul_assoc, mul_left_comm]

/-- Evaluation at any element of the separable closure is locally constant. -/
private lemma locallyConstant_eval (x : GeometricClosure k) :
    IsLocallyConstant (fun σ : Inertia k => σ x) := by
  apply (IsLocallyConstant.iff_exists_open _).mpr
  intro σ
  let H := MulAction.stabilizer (Inertia k) x
  have ho : IsOpen (H : Set (Inertia k)) := stabilizer_isOpen_of_isIntegral x
  refine ⟨(fun g => σ * g) '' (H : Set _), isOpenMap_mul_left σ _ ho,
    ⟨1, H.one_mem, mul_one σ⟩, ?_⟩
  rintro _ ⟨g, hg, rfl⟩
  exact congrArg σ (show g x = x from hg)

private lemma isClosed_action (n : ℕ) (f : GeometricClosure k → GeometricClosure k) :
    IsClosed {σ : Inertia k | ∀ x : GeometricClosure k, x ^ n = parameter k → σ x = f x} := by
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun x => isClosed_iInter fun _ =>
    (locallyConstant_eval x).isClosed_fiber (f x)

private lemma isClosed_primitive (hn : (n : k) ≠ 0) :
    IsClosed {σ : Inertia k | ∃ ξ : k, IsPrimitiveRoot ξ n ∧ ActsBy k σ n ξ} := by
  classical
  have he : {σ : Inertia k | ∃ ξ : k, IsPrimitiveRoot ξ n ∧ ActsBy k σ n ξ} =
      ⋃ ξ ∈ primitiveRoots n k, {σ : Inertia k | ActsBy k σ n ξ} := by
    ext σ
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, mem_primitiveRoots (level_pos hn),
      exists_prop]
  rw [he]
  exact isClosed_biUnion_finset fun ξ _ => isClosed_action n (fun x => constantMap k ξ * x)

/-- Closed conditions that descend under divisibility can be met simultaneously
if each invertible level can be treated separately. -/
private lemma all_levels (S : Set (Inertia k)) (hS : IsClosed S) (P : ℕ → Inertia k → Prop)
    (hc : ∀ n : ℕ, (n : k) ≠ 0 → IsClosed {σ | P n σ})
    (hr : ∀ n : ℕ, (n : k) ≠ 0 → ∀ d : ℕ, d ∣ n → ∀ σ, P n σ → P d σ)
    (he : ∀ n : ℕ, (n : k) ≠ 0 → ∃ σ ∈ S, P n σ) :
    ∃ σ ∈ S, ∀ n : ℕ, (n : k) ≠ 0 → P n σ := by
  let I := {n : ℕ // (n : k) ≠ 0}
  let one : I := ⟨1, by simp⟩
  let : Nonempty I := ⟨one⟩
  let T : I → Set (Inertia k) := fun n => S ∩ {σ | P n.val σ}
  have hT (n : I) : IsClosed (T n) := hS.inter (hc n.val n.property)
  have hdir : Directed (· ⊇ ·) T := by
    intro a b
    let c : I := ⟨a.val * b.val, by rw [Nat.cast_mul]; exact mul_ne_zero a.property b.property⟩
    have hsub (i : I) (hi : i.val ∣ c.val) : T c ⊆ T i :=
      fun σ hσ => ⟨hσ.1, hr _ c.property _ hi _ hσ.2⟩
    exact ⟨c, hsub a (dvd_mul_right _ _), hsub b (dvd_mul_left _ _)⟩
  obtain ⟨σ, hσ⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed T hdir
    (fun n => he n.val n.property) (fun n => (hT n).isCompact) hT
  exact ⟨σ, (Set.mem_iInter.mp hσ one).1,
    fun n hn => (Set.mem_iInter.mp hσ ⟨n, hn⟩).2⟩

/-- Match a given Galois element on one level by a power of a primitive rotation. -/
private lemma match_power (hn : (n : k) ≠ 0) {σ : Inertia k} {ζ : k}
    (hζ : IsPrimitiveRoot ζ n) (hs : ActsBy k σ n ζ) (δ : Inertia k) :
    ∃ i : ℕ, ∀ x : GeometricClosure k, x ^ n = parameter k → (σ ^ i) x = δ x := by
  obtain ⟨x, hx⟩ := radical_exists hn (parameter k)
  obtain ⟨i, hi⟩ := radical_orbit hn hζ hx (map_radical k δ hx)
  have hd : ActsBy k δ n (ζ ^ i) := acts_of_one hn hζ hx (by rw [map_pow, hi])
  exact ⟨i, fun y hy => (pow_rotation hs i y hy).trans (hd y hy).symm⟩

/-- Primitive action at every invertible level implies density in the quotient. -/
private lemma dense_of_primitive {σ : Inertia k}
    (hs : ∀ n : ℕ, (n : k) ≠ 0 → ∃ ξ : k, IsPrimitiveRoot ξ n ∧ ActsBy k σ n ξ) :
    Dense (Subgroup.zpowers (tameProjection k σ) : Set (TameInertia k)) := by
  intro q
  obtain ⟨δ, rfl⟩ := QuotientGroup.mk_surjective q
  let S := (tameProjection k) ⁻¹' closure
    (Subgroup.zpowers (tameProjection k σ) : Set (TameInertia k))
  have hS : IsClosed S := isClosed_closure.preimage (show Continuous (tameProjection k) from
    QuotientGroup.continuous_mk)
  let P (n : ℕ) (τ : Inertia k) := ∀ x : GeometricClosure k, x ^ n = parameter k → τ x = δ x
  have hr (n : ℕ) (hn : (n : k) ≠ 0) (d : ℕ) (hd : d ∣ n) (τ : Inertia k) (ht : P n τ) :
      P d τ := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := lift_radical hn hd hx
    rw [map_pow, map_pow, ht y hy]
  have he (n : ℕ) (hn : (n : k) ≠ 0) : ∃ τ ∈ S, P n τ := by
    obtain ⟨ζ, hζ, hσ⟩ := hs n hn
    obtain ⟨i, hi⟩ := match_power hn hζ hσ δ
    refine ⟨σ ^ i, Set.mem_preimage.mpr (subset_closure ?_), hi⟩
    rw [map_pow]
    exact Subgroup.npow_mem_zpowers _ _
  obtain ⟨τ, hτ, hmatch⟩ := all_levels S hS P (fun n _ => isClosed_action n δ) hr he
  have heq : (δ : TameInertia k) = tameProjection k τ := by
    apply QuotientGroup.eq.mpr
    intro n hn x hx
    change δ⁻¹ (τ x) = x
    rw [hmatch n hn x hx, ← AlgEquiv.mul_apply, inv_mul_cancel]
    rfl
  rw [heq]
  exact hτ

/-- Choose a topological generator of tame inertia inducing the given primitive rotation. -/
theorem tameGenerator : TameGeneratorStatement.{u} := by
  intro k _ _ m hm ζ hζ
  let S := {σ : Inertia k | ActsBy k σ m ζ}
  have hS : IsClosed S := isClosed_action m (fun x => constantMap k ζ * x)
  let P (n : ℕ) (σ : Inertia k) := ∃ ξ : k, IsPrimitiveRoot ξ n ∧ ActsBy k σ n ξ
  have hr (n : ℕ) (hn : (n : k) ≠ 0) (d : ℕ) (hd : d ∣ n) (σ : Inertia k) (hs : P n σ) :
      P d σ := by
    obtain ⟨ξ, hξ, hσ⟩ := hs
    exact ⟨ξ ^ (n / d), hξ.pow (level_pos hn) (Nat.div_mul_cancel hd).symm,
      restrict_rotation hn hd hσ⟩
  have he (n : ℕ) (hn : (n : k) ≠ 0) : ∃ σ ∈ S, P n σ := by
    have hmn : ((m * n : ℕ) : k) ≠ 0 := by rw [Nat.cast_mul]; exact mul_ne_zero hm hn
    obtain ⟨ξ, hξ, hζ'⟩ := lift_primitive hmn (dvd_mul_right m n) hζ
    obtain ⟨σ, hσ⟩ := exists_rotation hmn hξ
    refine ⟨σ, ?_, hr _ hmn n (dvd_mul_left _ _) σ ⟨ξ, hξ, hσ⟩⟩
    change ActsBy k σ m ζ
    rw [← hζ']
    exact restrict_rotation hmn (dvd_mul_right m n) hσ
  obtain ⟨σ, hs, hp⟩ := all_levels S hS P (fun _ hn => isClosed_primitive hn) hr he
  exact ⟨σ, dense_of_primitive hp, fun _ hd => restrict_rotation hm hd hs, hp⟩

end Langlands.Ngo.Local
