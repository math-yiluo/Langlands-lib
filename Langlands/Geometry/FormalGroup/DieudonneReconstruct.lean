import Langlands.Geometry.FormalGroup.DieudonneTowerHom

/-! # Constructing a tower from a free Dieudonné module -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000

universe u

open AlgebraicGeometry CategoryTheory

namespace Langlands.FiniteDieudonneRealization

variable {p : ℕ} [Fact p.Prime] {k : Type u} [Field k] [CharP k p] [PerfectRing k p]

local notation "W" => WittVector p k
local notation "Tower" => PDivisibleGroup (CommRingCat.of k) p
local notation "PG" => FinitePGroupScheme p k
local notation "J" => Ideal.span {(p : W)}

variable (D : FiniteDieudonneRealization p k) (M : DieudonneModule p k)

abbrev multiples (n : ℕ) : Submodule W M.X := (J) ^ n • ⊤

theorem stable (n : ℕ) {σ : W →+* W} (f : M.X →ₛₗ[σ] M.X) :
    multiples M n ≤ (multiples M n).comap f := by
  intro x hx
  obtain ⟨y, rfl⟩ := (DieudonneSystem.mem_pow n x).mp hx
  apply (DieudonneSystem.mem_pow n _).mpr
  exact ⟨f y, by rw [map_smulₛₗ, map_pow, map_natCast]⟩

/-- The finite quotient with the induced semilinear operators. -/
abbrev reduction (n : ℕ) : FiniteDieudonneModule p k where
  X := M.X ⧸ multiples M n
  finiteLength := by
    rw [← Module.length_ne_top_iff, multiples, DieudonneSystem.length_reduction]
    rw [← Nat.cast_mul]
    exact ENat.natCast_ne_top _
  F := (multiples M n).mapQ _ M.F (stable M n M.F)
  V := (multiples M n).mapQ _ M.V (stable M n M.V)
  FV := by
    intro x
    obtain ⟨y, rfl⟩ := (multiples M n).mkQ_surjective x
    exact congrArg (multiples M n).mkQ (M.FV y)
  VF := by
    intro x
    obtain ⟨y, rfl⟩ := (multiples M n).mkQ_surjective x
    exact congrArg (multiples M n).mkQ (M.VF y)

/-- A choice of finite models of the reductions equipped with quotient maps. -/
structure Models where
  T : ℕ → PG
  q : ∀ n, M.X →ₗ[W] (D.obj (T n)).X
  surj : ∀ n, Function.Surjective (q n)
  ker : ∀ n x, q n x = 0 ↔ ∃ z, (p : W) ^ n • z = x
  F : ∀ n x, q n (M.F x) = (D.obj (T n)).F (q n x)
  V : ∀ n x, q n (M.V x) = (D.obj (T n)).V (q n x)

def models : D.Models M := by
  choose T hT using fun n => D.essentiallySurjective (reduction M n)
  choose e he using fun n => (show ∃ e : (D.obj (T n)).X ≃ₗ[W] (reduction M n).X,
    (D.obj (T n)).Intertwines _ e.toLinearMap from hT n)
  let q (n : ℕ) := (e n).symm.toLinearMap.comp (multiples M n).mkQ
  have hq (n : ℕ) (x : M.X) : e n (q n x) = (multiples M n).mkQ x :=
    (e n).apply_symm_apply _
  refine ⟨T, q, fun n => (e n).symm.surjective.comp (multiples M n).mkQ_surjective, ?_, ?_, ?_⟩
  · intro n x
    rw [← (e n).injective.eq_iff, hq, map_zero, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero]
    exact DieudonneSystem.mem_pow n x
  · intro n x
    apply (e n).injective
    exact (hq n _).trans ((congrArg (reduction M n).F (hq n x).symm).trans
      ((he n).1 _).symm)
  · intro n x
    apply (e n).injective
    exact (hq n _).trans ((congrArg (reduction M n).V (hq n x).symm).trans
      ((he n).2 _).symm)

namespace Models

variable {D M} (A : Models D M)

/-- Realize multiplication by a power of p between the reductions. -/
theorem exists_map (m n d : ℕ) (h : m ≤ d + n) :
    ∃ f : (A.T m).G ⟶ (A.T n).G, ∀ x,
      (D.mapHom (A.T m) (A.T n) f).val (A.q n x) = (p : W)^d • A.q m x := by
  let g := (p : W)^d • A.q m
  have hz : ∀ x, A.q n x = 0 → g x = 0 := by
    intro x hx
    obtain ⟨y, rfl⟩ := (A.ker n x).mp hx
    unfold g
    rw [LinearMap.smul_apply, ← map_smul]
    apply (A.ker m _).mpr
    exact ⟨(p : W)^(d+n-m) • y, by rw [← mul_smul, ← pow_add, Nat.add_sub_of_le h,
      pow_add, mul_smul]⟩
  let u := DieudonneSystem.descend _ (A.surj n) g hz
  have hu (x) : u (A.q n x) = (p : W)^d • A.q m x :=
    DieudonneSystem.descend_apply _ _ g hz x
  have hi : (D.obj (A.T n)).Intertwines (D.obj (A.T m)) u := by
    constructor <;> intro z <;> obtain ⟨x, rfl⟩ := A.surj n z
    · rw [← A.F, hu, hu, A.F, map_smulₛₗ, map_pow, map_natCast]
    · rw [← A.V, hu, hu, A.V, map_smulₛₗ, map_pow, map_natCast]
  obtain ⟨f, hf⟩ := (D.mapHom (A.T m) (A.T n)).surjective ⟨u, hi⟩
  exact ⟨f, fun x => by rw [hf]; exact hu x⟩

variable {l m n : ℕ}

def incl (i : m ⟶ n) := (A.exists_map m n 0 (by simpa using leOfHom i)).choose

def tr (i : m ⟶ n) := (A.exists_map n m (n-m) (by have := leOfHom i; omega)).choose

theorem incl_apply (i : m ⟶ n) (x : M.X) :
    (D.mapHom (A.T m) (A.T n) (A.incl i)).val (A.q n x) = A.q m x := by
  simpa only [incl, pow_zero, one_smul] using
    (A.exists_map m n 0 (by simpa using leOfHom i)).choose_spec x

theorem tr_apply (i : m ⟶ n) (x : M.X) :
    (D.mapHom (A.T n) (A.T m) (A.tr i)).val (A.q m x) = (p : W)^(n-m) • A.q n x :=
  (A.exists_map n m (n-m) (by have := leOfHom i; omega)).choose_spec x

theorem ext {f g : (A.T m).G ⟶ (A.T n).G}
    (h : ∀ x, (D.mapHom (A.T m) (A.T n) f).val (A.q n x) =
      (D.mapHom (A.T m) (A.T n) g).val (A.q n x)) : f = g := by
  apply D.map_ext (T := A.T m) (U := A.T n)
  intro y
  obtain ⟨x, rfl⟩ := A.surj n y
  exact h x

abbrev diagram : ℕ ⥤ CommGroupScheme (Spec (CommRingCat.of k)) where
  obj n := (A.T n).G
  map i := A.incl i
  map_id n := by
    apply A.ext (m := n) (n := n)
    intro x
    rw [A.incl_apply, D.map_id]
    rfl
  map_comp {l m n} i j := by
    apply A.ext (m := l) (n := n)
    intro x
    rw [D.map_comp _ (A.T m), LinearMap.comp_apply, A.incl_apply, A.incl_apply, A.incl_apply]

theorem shortExact (m n : ℕ) : CommGroupScheme.AffineFppfShortExact
    (A.incl (homOfLE (Nat.le_add_left n m))) (A.tr (homOfLE (Nat.le_add_right m n))) := by
  apply (D.exact_iff (A.T n) (A.T (m+n)) (A.T m) _ _).mpr
  refine ⟨?_, ?_, ?_⟩
  · apply (injective_iff_map_eq_zero _).mpr
    intro y hy
    obtain ⟨x, rfl⟩ := A.surj m y
    rw [A.tr_apply, Nat.add_sub_cancel_left, ← map_smul, A.ker] at hy
    obtain ⟨z, hz⟩ := hy
    rw [Nat.add_comm m n, pow_add, mul_smul] at hz
    exact (A.ker m x).mpr ⟨z, smul_right_injective _ (pow_ne_zero n (WittVector.p_nonzero p k)) hz⟩
  · intro y
    obtain ⟨x, rfl⟩ := A.surj (m+n) y
    rw [A.incl_apply, A.ker]
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨A.q m z, by rw [A.tr_apply, Nat.add_sub_cancel_left, map_smul]⟩
    · rintro ⟨w, hw⟩
      obtain ⟨z, rfl⟩ := A.surj m w
      rw [A.tr_apply, Nat.add_sub_cancel_left, ← map_smul, ← sub_eq_zero, ← map_sub,
        A.ker] at hw
      obtain ⟨b, hb⟩ := hw
      refine ⟨z - (p : W)^m • b, ?_⟩
      rw [smul_sub, ← mul_smul, ← pow_add, Nat.add_comm n m, hb, sub_sub_cancel]
  · intro y
    obtain ⟨x, rfl⟩ := A.surj n y
    exact ⟨A.q (m+n) x, A.incl_apply _ x⟩

/-- The actual tower, with transfer dual to multiplication between reductions. -/
abbrev tower : Tower where
  inclusions := A.diagram
  transfer i := A.tr i
  transfer_id n := by
    apply A.ext (m := n) (n := n)
    intro x
    rw [A.tr_apply, D.map_id, Nat.sub_self, pow_zero, one_smul]
    rfl
  transfer_comp {l m n} i j := by
    apply A.ext (m := n) (n := l)
    intro x
    rw [D.map_comp _ (A.T m), LinearMap.comp_apply, A.tr_apply, A.tr_apply, map_smul,
      A.tr_apply, ← mul_smul, ← pow_add, show m-l+(n-m) = n-l by
        have := leOfHom i; have := leOfHom j; omega]
  finiteLocallyFree n := ⟨(A.T n).finite, (A.T n).flat, (A.T n).fp⟩
  multiplication {m n} i := by
    change A.tr i ≫ A.incl i = _
    apply A.ext (m := n) (n := n)
    intro x
    rw [D.map_comp _ (A.T m), LinearMap.comp_apply, A.incl_apply, A.tr_apply, D.map_p_pow]
  shortExact := A.shortExact

/-- The projections define a single map into the limit. -/
def toLimit : M.X →ₗ[W] (D.system A.tower).sections where
  toFun x := ⟨fun n => A.q n x, fun h => A.incl_apply (homOfLE h) x⟩
  map_add' x y := (D.system A.tower).ext fun n => (A.q n).map_add x y
  map_smul' a x := (D.system A.tower).ext fun n => (A.q n).map_smul a x

theorem toLimit_bijective : Function.Bijective A.toLimit := by
  apply DieudonneSystem.bijective_of_mod
  · intro x hx
    have hz : A.q 1 x = 0 := congrArg ((D.system A.tower).ev 1) hx
    rw [A.ker, pow_one] at hz
    exact hz
  · intro y
    obtain ⟨x, hx⟩ := A.surj 1 ((D.system A.tower).ev 1 y)
    refine ⟨x, ?_⟩
    have he := (D.system A.tower).ev_eq_zero_iff 1 (A.toLimit x - y)
    rw [pow_one] at he
    exact he.mp (by rw [map_sub, sub_eq_zero]; exact hx)

theorem iso : (D.system A.tower).limit.Isomorphic M := by
  let e := LinearEquiv.ofBijective A.toLimit A.toLimit_bijective
  have hf (x : M.X) : e (M.F x) = (D.system A.tower).limit.F (e x) :=
    (D.system A.tower).ext fun n => A.F n x
  have hv (x : M.X) : e (M.V x) = (D.system A.tower).limit.V (e x) :=
    (D.system A.tower).ext fun n => A.V n x
  refine ⟨e.symm, ?_, ?_⟩
  · intro x
    exact e.symm_apply_eq.mpr ((hf (e.symm x)).trans
      (congrArg (D.system A.tower).limit.F (e.apply_symm_apply x))).symm
  · intro x
    exact e.symm_apply_eq.mpr ((hv (e.symm x)).trans
      (congrArg (D.system A.tower).limit.V (e.apply_symm_apply x))).symm

end Models

/-- The contravariant integral realization on p-divisible groups. -/
abbrev integral : DieudonneRealization p k where
  obj G := (D.system G).limit
  mapHom := D.homEquiv
  map_id := D.homEquiv_id
  map_comp _ _ _ := D.homEquiv_comp
  essentiallySurjective N := ⟨(D.models N).tower, (D.models N).iso⟩
  finrank_eq_height := D.height
  etale_iff := D.etale

end Langlands.FiniteDieudonneRealization
