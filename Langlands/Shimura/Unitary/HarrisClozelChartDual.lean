import Langlands.Shimura.Unitary.HarrisClozelUnitarySatakeScalar
import Langlands.Shimura.LevelHeckeInversion

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1200000

open NumberField Langlands.Global.AdelicFunctoriality

namespace Langlands.Shimura.HarrisClozel
open KottwitzUnramified UnitaryFundamentalLemma LevelHecke

section Cosets
variable {G : Type} [Group G] {J : Subgroup G} (d : G →* G)
  (hd : Function.Involutive d) (hJ : ∀ x ∈ J, d x ∈ J)

/-- The permutation induced by a level-preserving involution. -/
def dualCosets : Equiv.Perm (G ⧸ J) :=
  let f : G ⧸ J → G ⧸ J := Quotient.map' d fun a b h => by
    rw [QuotientGroup.leftRel_apply] at h ⊢
    rw [← map_inv, ← map_mul]
    exact hJ _ h
  have hf : Function.Involutive f := by
    intro q
    induction q using QuotientGroup.induction_on with
    | H g => exact congrArg (QuotientGroup.mk (s := J)) (hd g)
  ⟨f, f, hf, hf⟩

theorem dualCosets_mk (g : G) : dualCosets d hd hJ g = (d g : G ⧸ J) := rfl

theorem mapDomain_dual {Λ : Type} (e : G ⧸ J → Λ) (s : Λ → Λ)
    (he : ∀ q, e (dualCosets d hd hJ q) = s (e q))
    (a b : LevelHeckeAlgebra ℚ J)
    (hab : ∀ x : G, b.1 (d x : G ⧸ J) = a.1 (x : G ⧸ J)) :
    b.1.mapDomain e = (a.1.mapDomain e).mapDomain s := by
  have hb : b.1 = a.1.mapDomain (dualCosets d hd hJ) := by
    ext q
    obtain ⟨q, rfl⟩ := (dualCosets d hd hJ).surjective q
    rw [Finsupp.mapDomain_apply_of_injective (dualCosets d hd hJ).injective]
    induction q using QuotientGroup.induction_on with
    | H g => exact hab g
  rw [hb, ← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp,
    show e ∘ dualCosets d hd hJ = s ∘ e from funext he]

end Cosets

variable {K : Type} [Field K] [NumberField K] {n p : ℕ} [Fact p.Prime]
local notation "P" => rationalPrimePlace p
local notation "M" => MatrixProduct K P n
local notation "L" => LinearPoints K n p
local notation "J" => linearLevel K n p

/-- The negative reversal of each exponent tuple. -/
def dualExponent (a : Exponents K n p) : Exponents K n p := fun w i => -a w i.rev

/-- Transposition across the opposite diagonal at each place. -/
def antiTranspose (X : M) : M := fun w =>
  Matrix.reindexAlgEquiv (w.1.adicCompletion K) (w.1.adicCompletion K) Fin.revPerm (X w).transpose

theorem antiTranspose_apply (X : M) (w : FinitePlacesAbove K P) (i j : Fin n) :
    antiTranspose X w i j = X w j.rev i.rev := rfl

theorem antiTranspose_mul (X Y : M) :
    antiTranspose (X * Y) = antiTranspose Y * antiTranspose X := by
  funext w
  simp only [antiTranspose, Pi.mul_apply, Matrix.transpose_mul, map_mul]

theorem antiTranspose_one : antiTranspose (1 : M) = 1 := by
  funext w
  simp [antiTranspose]

/-- Inverse transpose conjugated by the coordinate reversal matrix. -/
def linearDual : L →* L where
  toFun x := ⟨antiTranspose x.inv, antiTranspose x.val,
    by rw [← antiTranspose_mul, x.val_inv, antiTranspose_one],
    by rw [← antiTranspose_mul, x.inv_val, antiTranspose_one]⟩
  map_one' := Units.ext antiTranspose_one
  map_mul' x y := Units.ext (antiTranspose_mul y.inv x.inv)

theorem linearDual_involutive : Function.Involutive (linearDual (K := K) (n := n) (p := p)) := by
  intro x
  apply Units.ext
  change antiTranspose (antiTranspose x.val) = x.val
  ext w i j
  simp only [antiTranspose_apply, Fin.rev_rev]

theorem linearDual_mem (x : L) (hx : x ∈ J) : linearDual x ∈ J :=
  ⟨fun w i j => hx.2 w j.rev i.rev, fun w i j => hx.1 w j.rev i.rev⟩

variable [IsTotallyComplex K]

theorem linearDual_diagonal {x : L} {a : Exponents K n p} (h : IsDiagonalPower a x) :
    IsDiagonalPower (dualExponent a) (linearDual x) := by
  have hx : x = cocharMatrixUnit K P n a := Units.ext (funext fun w =>
    (h w).trans (isDiagonalPower_cocharMatrixUnit a w).symm)
  rw [hx]
  suffices linearDual (cocharMatrixUnit K P n a) = cocharMatrixUnit K P n (dualExponent a) by
    rw [this]
    exact isDiagonalPower_cocharMatrixUnit _
  apply Units.ext
  change antiTranspose (cocharMatrixUnit K P n a).inv = _
  ext w i j
  rw [antiTranspose_apply]
  by_cases h : i = j
  · subst j
    simp [cocharMatrixUnit, dualExponent]
  · simp [cocharMatrixUnit, Matrix.diagonal_apply_ne _ h, Matrix.diagonal_apply_ne _
      (show j.rev ≠ i.rev from Fin.rev_injective.ne (Ne.symm h))]

theorem linearDual_upper {x : L} (h : IsUpperUnipotent x) : IsUpperUnipotent (linearDual x) := by
  have hu : IsUpper K P n x.val := h.2
  refine ⟨?_, fun w i j hij => hu.inv w (Fin.rev_lt_rev.mpr hij)⟩
  intro w i
  have hd := congrArg (fun X : M => X w i.rev i.rev) (diagPart_mul_of_isUpper hu hu.inv)
  rw [← Units.val_mul, mul_inv_cancel] at hd
  change ((x⁻¹ : L) : M) w i.rev i.rev = 1
  simpa only [diagPart, Units.val_one, Pi.one_apply, Matrix.one_apply_eq, Pi.mul_apply,
    Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq, h.1, one_mul] using hd.symm

theorem linearDual_exponent (I : LinearIwasawaExponents K n p) (q : L ⧸ J) :
    I.exponent (dualCosets linearDual linearDual_involutive linearDual_mem q) =
      dualExponent (I.exponent q) := by
  apply (I.exponent_spec _ _).mpr
  obtain ⟨t, u, ht, hu, hq⟩ := (I.exponent_spec q _).mp rfl
  refine ⟨linearDual t, linearDual u, linearDual_diagonal ht, linearDual_upper hu, ?_⟩
  rw [hq, dualCosets_mk, map_mul]

end Langlands.Shimura.HarrisClozel
