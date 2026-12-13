import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.LinearAlgebra.Isomorphisms
import Langlands.Geometry.FormalGroup.FiniteDieudonneModule
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.AdicCompletion.Functoriality
import Mathlib.RingTheory.WittVector.DiscreteValuationRing

/-! # Inverse systems of finite Dieudonné modules -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 800000

universe u

namespace Langlands

variable (p : ℕ) [Fact p.Prime] (k : Type u) [Field k] [CharP k p] [PerfectRing k p]

local notation "W" => WittVector p k
local notation "J" => Ideal.span {(p : W)}

/-- The restriction and multiplication maps on the modules of finite levels. -/
structure DieudonneSystem where
  M : ℕ → FiniteDieudonneModule p k
  res : ∀ {m n : ℕ}, m ≤ n → (M n).X →ₗ[W] (M m).X
  up : ∀ {m n : ℕ}, m ≤ n → (M m).X →ₗ[W] (M n).X
  res_inter : ∀ {m n : ℕ} (h : m ≤ n), (M n).Intertwines (M m) (res h)
  res_id : ∀ (n : ℕ) (x : (M n).X), res (le_refl n) x = x
  res_comp : ∀ {l m n : ℕ} (h : l ≤ m) (j : m ≤ n) (x : (M n).X),
    res h (res j x) = res (h.trans j) x
  res_surj : ∀ {m n : ℕ} (h : m ≤ n), Function.Surjective (res h)
  up_inj : ∀ {m n : ℕ} (h : m ≤ n), Function.Injective (up h)
  exact : ∀ m n : ℕ, Function.Exact (up (Nat.le_add_right m n)) (res (Nat.le_add_left n m))
  mul : ∀ {m n : ℕ} (h : m ≤ n) (x : (M n).X), up h (res h x) = (p : W) ^ (n-m) • x
  killed : ∀ (n : ℕ) (x : (M n).X), (p : W) ^ n • x = 0

namespace DieudonneSystem

variable {p k} (A : DieudonneSystem p k)

/-- Compatible sequences for the restriction maps. -/
def sections : Submodule W (∀ n, (A.M n).X) where
  carrier := {x | ∀ {m n : ℕ} (h : m ≤ n), A.res h (x n) = x m}
  zero_mem' := fun h => map_zero (A.res h)
  add_mem' := by
    intro x y hx hy m n h
    exact (map_add _ _ _).trans (congrArg₂ (· + ·) (hx h) (hy h))
  smul_mem' := by
    intro a x hx m n h
    exact (map_smul _ a _).trans (congrArg (a • ·) (hx h))

/-- Projection from the inverse limit. -/
def ev (n : ℕ) : A.sections →ₗ[W] (A.M n).X :=
  (LinearMap.proj n).comp A.sections.subtype

theorem res_ev {m n : ℕ} (h : m ≤ n) (x : A.sections) : A.res h (A.ev n x) = A.ev m x :=
  x.property h

theorem ext {x y : A.sections} (h : ∀ n, A.ev n x = A.ev n y) : x = y :=
  Subtype.ext (funext h)

theorem up_ev {m n : ℕ} (h : m ≤ n) (x : A.sections) :
    A.up h (A.ev m x) = (p : W) ^ (n-m) • A.ev n x := by
  rw [← A.res_ev h x, A.mul]

theorem ev_surjective (n : ℕ) : Function.Surjective (A.ev n) := by
  intro a
  let B (m : ℕ) := {x : (A.M m).X // ∀ h : m ≤ n, x = A.res h a}
  have nextLift (m : ℕ) (x : B m) : ∃ y : B (m+1), A.res (Nat.le_succ m) y.val = x.val := by
    by_cases h : m+1 ≤ n
    · exact ⟨⟨A.res h a, fun _ => rfl⟩, (A.res_comp _ h a).trans (x.property _).symm⟩
    · obtain ⟨y, hy⟩ := A.res_surj (Nat.le_succ m) x.val
      exact ⟨⟨y, fun h' => (h h').elim⟩, hy⟩
  let b : ∀ m, B m := Nat.rec (motive := B) ⟨A.res (Nat.zero_le n) a, fun _ => rfl⟩
    (fun m x => (nextLift m x).choose)
  have step (m : ℕ) : A.res (Nat.le_succ m) (b (m+1)).val = (b m).val :=
    (nextLift m (b m)).choose_spec
  refine ⟨⟨fun m => (b m).val, ?_⟩, ((b n).property le_rfl).trans (A.res_id n a)⟩
  intro i j h
  change A.res h (b j).val = (b i).val
  induction h with
  | refl => exact A.res_id _ _
  | @step j h ih => rw [← A.res_comp h (Nat.le_succ j), step, ih]

theorem ev_eq_zero_iff (n : ℕ) (x : A.sections) :
    A.ev n x = 0 ↔ ∃ y : A.sections, (p : W) ^ n • y = x := by
  constructor
  · intro hx
    have div (m : ℕ) : ∃ y : (A.M m).X, A.up (Nat.le_add_right m n) y = A.ev (m+n) x :=
      (A.exact m n _).mp ((A.res_ev _ x).trans hx)
    choose y hy using div
    have compat {i j : ℕ} (h : i ≤ j) : A.res h (y j) = y i := by
      apply A.up_inj (Nat.le_add_right i n)
      obtain ⟨z, hz⟩ := A.res_surj (Nat.le_add_right j n) (y j)
      have hz' : (p : W) ^ n • z = A.ev (j+n) x := by
        have t := A.mul (Nat.le_add_right j n) z
        rw [hz, hy, Nat.add_sub_cancel_left] at t
        exact t.symm
      rw [← hz, A.res_comp, hy]
      let g := Nat.add_le_add_right h n
      rw [← A.res_comp (Nat.le_add_right i n) g, A.mul, Nat.add_sub_cancel_left,
        ← map_smul, hz', A.res_ev]
    let t : A.sections := ⟨y, fun h => compat h⟩
    refine ⟨t, A.ext fun m => ?_⟩
    have he : A.ev (m+n) ((p : W) ^ n • t) = A.ev (m+n) x := by
      rw [map_smul, ← hy m]
      have h := A.up_ev (Nat.le_add_right m n) t
      rw [Nat.add_sub_cancel_left] at h
      exact h.symm
    exact (A.res_ev (Nat.le_add_right m n) _).symm.trans
      ((congrArg (A.res (Nat.le_add_right m n)) he).trans (A.res_ev _ _))
  · rintro ⟨y, rfl⟩
    rw [map_smul, A.killed]

omit [CharP k p] [PerfectRing k p] in
theorem mem_pow {X : Type u} [AddCommGroup X] [Module W X] (n : ℕ) (x : X) :
    x ∈ ((J) ^ n • ⊤ : Submodule W X) ↔ ∃ y : X, (p : W) ^ n • y = x := by
  rw [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul,
    Submodule.mem_smul_pointwise_iff_exists]
  simp

theorem ker_ev (n : ℕ) : LinearMap.ker (A.ev n) = (J) ^ n • ⊤ := by
  ext x
  rw [LinearMap.mem_ker, ev_eq_zero_iff, mem_pow]

instance haus : IsHausdorff (J) A.sections where
  haus' x hx := by
    apply A.ext
    intro n
    have h := SModEq.sub_mem.mp (hx n)
    rwa [sub_zero, ← A.ker_ev, LinearMap.mem_ker, ← (A.ev n).map_zero] at h

instance torsionFree : Module.IsTorsionFree W A.sections := by
  apply Module.isTorsionFree_iff_smul_eq_zero.mpr
  intro a x hax
  by_cases ha : a = 0
  · exact Or.inl ha
  obtain ⟨n, b, rfl⟩ := WittVector.exists_eq_pow_p_mul' a ha
  right
  rw [mul_smul] at hax
  have h : (b : W) • x = 0 := by
    apply A.ext
    intro m
    apply A.up_inj (Nat.le_add_right m n)
    rw [A.up_ev, Nat.add_sub_cancel_left, ← map_smul, hax, map_zero, map_zero, map_zero]
  exact b.isUnit.smul_eq_zero.mp h

/-- Completeness of a product of copies of the Witt ring, coordinate by coordinate. -/
theorem pi_precomplete (ι : Type) : IsPrecomplete (J) (ι → W) where
  prec' f hf := by
    have ex (i : ι) : ∃ a : W, ∀ n : ℕ, f n i ≡ a [SMOD ((J) ^ n • ⊤ : Submodule W W)] := by
      apply IsPrecomplete.prec' (I := J) (fun n => f n i)
      intro m n h
      rw [SModEq.sub_mem, mem_pow]
      obtain ⟨z, hz⟩ := (mem_pow _ _).mp (SModEq.sub_mem.mp (hf h))
      exact ⟨z i, congrFun hz i⟩
    choose a ha using ex
    refine ⟨a, fun n => ?_⟩
    rw [SModEq.sub_mem, mem_pow]
    choose z hz using fun i => (mem_pow _ _).mp (SModEq.sub_mem.mp (ha i n))
    exact ⟨z, funext hz⟩

instance finite : Module.Finite W A.sections := by
  have : IsNoetherian W (A.M 1).X :=
    (isFiniteLength_iff_isNoetherian_isArtinian.mp (A.M 1).finiteLength).1
  have : Module.Finite W (A.M 1).X := ⟨IsNoetherian.noetherian ⊤⟩
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' W (A.M 1).X
  obtain ⟨g, hg⟩ := Module.projective_lifting_property (A.ev 1) f (A.ev_surjective 1)
  have := pi_precomplete (p := p) (k := k) (Fin n)
  apply Module.Finite.of_surjective g
  apply surjective_of_mkQ_comp_surjective (I := J)
  intro x
  obtain ⟨y, rfl⟩ := (J • (⊤ : Submodule W A.sections)).mkQ_surjective x
  obtain ⟨z, hz⟩ := hf (A.ev 1 y)
  refine ⟨z, (Submodule.Quotient.eq _).mpr ?_⟩
  have h := A.ker_ev 1
  rw [pow_one] at h
  rw [← h, LinearMap.mem_ker, map_sub, sub_eq_zero]
  exact (LinearMap.congr_fun hg z).trans hz

/-- The integral module of compatible sequences, with componentwise operators. -/
abbrev limit : DieudonneModule p k where
  X := A.sections
  free := Module.free_of_finite_type_torsion_free'
  F := {
    toFun := fun x => ⟨fun n => (A.M n).F (A.ev n x), by
      intro m n h
      exact (A.res_inter h).1 _ |>.trans (congrArg (A.M m).F (A.res_ev h x))⟩
    map_add' := fun x y => A.ext fun n => (A.M n).F.map_add (A.ev n x) (A.ev n y)
    map_smul' := fun a x => A.ext fun n => (A.M n).F.map_smulₛₗ a (A.ev n x) }
  V := {
    toFun := fun x => ⟨fun n => (A.M n).V (A.ev n x), by
      intro m n h
      exact (A.res_inter h).2 _ |>.trans (congrArg (A.M m).V (A.res_ev h x))⟩
    map_add' := fun x y => A.ext fun n => (A.M n).V.map_add (A.ev n x) (A.ev n y)
    map_smul' := fun a x => A.ext fun n => (A.M n).V.map_smulₛₗ a (A.ev n x) }
  FV := fun x => A.ext fun n => (A.M n).FV (A.ev n x)
  VF := fun x => A.ext fun n => (A.M n).VF (A.ev n x)

theorem ev_F (n : ℕ) (x : A.limit.X) : A.ev n (A.limit.F x) = (A.M n).F (A.ev n x) := rfl

theorem ev_V (n : ℕ) (x : A.limit.X) : A.ev n (A.limit.V x) = (A.M n).V (A.ev n x) := rfl

/-- The level quotient isomorphism induced by evaluation. -/
def levelEquiv (n : ℕ) : (A.sections ⧸ ((J) ^ n • ⊤ : Submodule W A.sections)) ≃ₗ[W] (A.M n).X :=
  (Submodule.quotEquivOfEq _ _ (A.ker_ev n).symm).trans
    (LinearMap.quotKerEquivOfSurjective _ (A.ev_surjective n))

variable {X Y : Type u} [AddCommGroup X] [Module (WittVector p k) X] [AddCommGroup Y] [Module (WittVector p k) Y]

/-- Lift a bijection modulo p to a bijection, using separation in the source
and cancellation of p in the target. -/
theorem bijective_of_mod [Module.Finite W X] [Module.Finite W Y] [Module.IsTorsionFree W Y]
    (f : X →ₗ[W] Y)
    (hinj : ∀ x, f x = 0 → ∃ z, (p : W) • z = x)
    (hsurj : ∀ y, ∃ x z, (p : W) • z = f x - y) : Function.Bijective f := by
  have hJ : (J) ≠ ⊤ := by
    rw [← (WittVector.irreducible p (k := k)).maximalIdeal_eq]
    exact Ideal.IsMaximal.ne_top inferInstance
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    apply (IsHausdorff.of_isLocalRing (J) X hJ).haus'
    intro n
    rw [SModEq.sub_mem, sub_zero, mem_pow]
    induction n generalizing x with
    | zero => exact ⟨x, by simp⟩
    | succ n ih =>
      obtain ⟨y, rfl⟩ := hinj x hx
      rw [map_smul, smul_eq_zero] at hx
      obtain ⟨z, rfl⟩ := ih y (hx.resolve_left (WittVector.p_nonzero p k))
      exact ⟨z, by rw [pow_succ', mul_smul]⟩
  · obtain ⟨n, g, hg⟩ := Module.Finite.exists_fin' W X
    have := pi_precomplete (p := p) (k := k) (Fin n)
    have := IsHausdorff.of_isLocalRing (J) Y hJ
    suffices Function.Surjective (f.comp g) from fun y =>
      let ⟨z,hz⟩ := this y
      ⟨g z,hz⟩
    apply surjective_of_mkQ_comp_surjective (I := J)
    intro y
    obtain ⟨w, rfl⟩ := (J • (⊤ : Submodule W Y)).mkQ_surjective y
    obtain ⟨x, z, hz⟩ := hsurj w
    obtain ⟨v, rfl⟩ := hg x
    refine ⟨v, (Submodule.Quotient.eq _).mpr ?_⟩
    rw [Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists]
    exact ⟨z, Submodule.mem_top, hz⟩

/-- The length of a reduction of a finite free Witt module. -/
theorem length_reduction (X : Type u) [AddCommGroup X] [Module W X] [Module.Finite W X]
    [Module.Free W X] (n : ℕ) :
    Module.length W (X ⧸ ((J) ^ n • ⊤ : Submodule W X)) = Module.finrank W X * (n : ℕ∞) := by
  let e := (Module.finBasis W X).equivFun
  let f : X →ₗ[W] (Fin (Module.finrank W X) → W ⧸ (J) ^ n) :=
    LinearMap.pi fun i => ((J) ^ n).mkQ.comp ((LinearMap.proj i).comp e.toLinearMap)
  have hf : Function.Surjective f := by
    intro y
    choose z hz using fun i => ((J) ^ n).mkQ_surjective (y i)
    refine ⟨e.symm z, funext fun i => ?_⟩
    change ((J) ^ n).mkQ (e (e.symm z) i) = _
    rw [LinearEquiv.apply_symm_apply, hz]
  have hk : LinearMap.ker f = ((J) ^ n • ⊤ : Submodule W X) := by
    ext x
    rw [LinearMap.mem_ker, mem_pow]
    constructor
    · intro h
      have he (i : Fin (Module.finrank W X)) : ∃ a : W, (p : W) ^ n * a = e x i := by
        have hi : e x i ∈ (J) ^ n := (Submodule.Quotient.mk_eq_zero _).mp (congrFun h i)
        rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hi
        exact ⟨hi.choose, hi.choose_spec.symm⟩
      choose z hz using he
      refine ⟨e.symm z, e.injective ?_⟩
      rw [map_smul, LinearEquiv.apply_symm_apply]
      exact funext hz
    · rintro ⟨y, rfl⟩
      funext i
      apply (Submodule.Quotient.mk_eq_zero _).mpr
      change e ((p : W) ^ n • y) i ∈ (J) ^ n
      rw [map_smul, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      exact ⟨e y i, rfl⟩
  rw [← hk, (LinearMap.quotKerEquivOfSurjective f hf).length_eq, Module.length_pi,
    ← (WittVector.irreducible p (k := k)).maximalIdeal_eq,
    IsDiscreteValuationRing.length_quotient_pow_maximalIdeal]
  simp

/-- Surjective projections extend the étaleness criterion in both directions. -/
theorem bijective_F_iff : Function.Bijective A.limit.F ↔ ∀ n, Function.Bijective (A.M n).F := by
  constructor
  · intro h n
    constructor
    · apply (injective_iff_map_eq_zero _).mpr
      intro x hx
      obtain ⟨y, rfl⟩ := A.ev_surjective n x
      obtain ⟨z, hz⟩ := (A.ev_eq_zero_iff n (A.limit.F y)).mp hx
      obtain ⟨t, rfl⟩ := h.2 z
      have he : A.limit.F ((p : W) ^ n • t) = A.limit.F y := by
        rw [map_smulₛₗ, map_pow, map_natCast, hz]
      exact (A.ev_eq_zero_iff n y).mpr ⟨t, h.1 he⟩
    · intro x
      obtain ⟨y, rfl⟩ := A.ev_surjective n x
      obtain ⟨z, rfl⟩ := h.2 y
      exact ⟨A.ev n z, rfl⟩
  · intro h
    constructor
    · intro x y he
      exact A.ext fun n => (h n).1 (congrArg (A.ev n) he)
    · intro x
      choose y hy using fun n => (h n).2 (A.ev n x)
      refine ⟨⟨y, ?_⟩, A.ext hy⟩
      intro m n j
      apply (h m).1
      rw [← (A.res_inter j).1, hy, A.res_ev, hy]

/-- Factor a linear map through a specified surjective projection. -/
def descend {Z : Type u} [AddCommGroup Z] [Module W Z]
    (q : X →ₗ[W] Y) (hq : Function.Surjective q) (f : X →ₗ[W] Z)
    (hf : ∀ x, q x = 0 → f x = 0) : Y →ₗ[W] Z :=
  (q.ker.liftQ f (fun x hx => hf x hx)).comp (LinearMap.quotKerEquivOfSurjective q hq).symm.toLinearMap

omit [CharP k p] [PerfectRing k p] in
theorem descend_apply {Z : Type u} [AddCommGroup Z] [Module W Z]
    (q : X →ₗ[W] Y) (hq : Function.Surjective q) (f : X →ₗ[W] Z)
    (hf : ∀ x, q x = 0 → f x = 0) (x : X) : descend q hq f hf (q x) = f x := by
  let e := LinearMap.quotKerEquivOfSurjective q hq
  change (q.ker.liftQ f (fun z hz => hf z hz)) (e.symm (e (Submodule.Quotient.mk x))) = _
  rw [LinearEquiv.symm_apply_apply]
  rfl

end DieudonneSystem
end Langlands
