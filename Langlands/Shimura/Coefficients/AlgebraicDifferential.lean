import Langlands.Shimura.Coefficients.Algebraic
import Langlands.Shimura.Unitary.SimilitudeLieAlgebra
import Mathlib.Algebra.DualNumber

/-!
# The differential of an algebraic representation of a similitude group

For an involution `σ` of an `R`-algebra `A` and an algebraic representation
`ρ : σ.AlgebraicRepresentation W` (module `Langlands.Shimura.Coefficients.Algebraic`), this module
defines the differential of `ρ` by the dual-number construction of the Lie algebra of an
algebraic group (Milne 2017, 10.18–10.22, printed pp. 191–193): the Lie algebra over `S` is the
kernel of `G(S[ε]) → G(S)`, and a homomorphism carries `1 + εX` to `1 + ε Lie(f)(X)`.

* `DualRing S` is the ring `S[ε] = S ⊕ Sε`, `ε² = 0`, a type synonym of Mathlib's `DualNumber S`
  carrying only its ring and algebra structures.
* For `X ∈ S ⊗_R A` with `X + X* = c · 1`, `σ.tangentPoint X c h` is the point `1 + εX` of the
  similitude group over `S[ε]`, with multiplier `1 + εc`; it reduces to `1` modulo `ε`.
* `ρ.tangentDifferential X c h ∈ End_S(S ⊗_R W)` is the `ε`-coefficient of `ρ(1 + εX)`, so that
  `ρ(1 + εX) y = y + ε dρ(X, c) y` (`act_tangentPoint_dualIncl`). It is additive and `S`-linear in
  `(X, c)`, natural in `S`, equivariant (`dρ(gXg⁻¹, c) ρ(g) = ρ(g) dρ(X, c)`) and carries
  commutators to commutators (`tangentDifferential_commutator`).
* When `S → S ⊗_R A` is injective, `X` determines `c`, and `ρ.differential S hS` is the resulting
  homomorphism of Lie algebras over `S` from `(σ.baseChange S).similitudeLieAlgebra` to
  `Module.End S (S ⊗_R W)`, with `differential_pointsAdjoint`: `dρ(Ad(g) X) ρ(g) = ρ(g) dρ(X)`.
* `towerLie σ L S` compares the Lie algebras of `σ` over `S` and of `σ ⊗ L` over an `L`-algebra
  `S`, compatibly with the adjoint actions.

See `AlgebraicDifferential.md`.
-/

noncomputable section

open scoped TensorProduct

set_option autoImplicit false

universe u v w

namespace Langlands.Shimura

/-! ## The dual numbers -/

/-- The dual numbers `S[ε] = S ⊕ S ε` with `ε² = 0`, as a type synonym of Mathlib's
`DualNumber S` that carries only its commutative ring structure, its `S`-algebra structure and,
for an `R`-algebra `S`, the `R`-algebra structure through `S`. The synonym avoids the several
scalar actions that Mathlib's `DualNumber S` (a `TrivSqZeroExt`) carries over an `R`-algebra `S`,
which do not unify with the ones used on `S[ε] ⊗_R W`. -/
def DualRing (S : Type*) : Type _ := DualNumber S

namespace DualRing

variable (S : Type*) [CommRing S]

instance : CommRing (DualRing S) := inferInstanceAs (CommRing (DualNumber S))

instance : Algebra S (DualRing S) := inferInstanceAs (Algebra S (DualNumber S))

variable {S}

/-- The element `ε`. -/
def eps : DualRing S := DualNumber.eps

/-- The constant part `a + bε ↦ a`, an `S`-algebra homomorphism. -/
def fst : DualRing S →ₐ[S] S := TrivSqZeroExt.fstHom S S S

/-- The `ε`-coefficient `a + bε ↦ b`, an `S`-linear map. -/
def snd : DualRing S →ₗ[S] S := TrivSqZeroExt.sndHom S S

theorem eps_mul_eps : (eps : DualRing S) * eps = 0 := DualNumber.eps_mul_eps

@[simp] theorem fst_algebraMap (s : S) : fst (algebraMap S (DualRing S) s) = s := rfl

@[simp] theorem snd_algebraMap (s : S) : snd (algebraMap S (DualRing S) s) = 0 := rfl

@[simp] theorem fst_eps : fst (eps : DualRing S) = 0 := rfl

@[simp] theorem snd_eps : snd (eps : DualRing S) = 1 := rfl

@[simp] theorem fst_mul (x y : DualRing S) : fst (x * y) = fst x * fst y := map_mul fst x y

@[simp] theorem snd_mul (x y : DualRing S) : snd (x * y) = fst x * snd y + snd x * fst y :=
  DualNumber.snd_mul (R := S) x y

@[simp] theorem fst_smul (s : S) (x : DualRing S) : fst (s • x) = s * fst x := by
  rw [map_smul, smul_eq_mul]

@[simp] theorem snd_smul (s : S) (x : DualRing S) : snd (s • x) = s * snd x := by
  rw [map_smul, smul_eq_mul]

@[simp] theorem fst_add (x y : DualRing S) : fst (x + y) = fst x + fst y := map_add fst x y

@[simp] theorem snd_add (x y : DualRing S) : snd (x + y) = snd x + snd y := map_add snd x y

@[simp] theorem fst_one : fst (1 : DualRing S) = 1 := map_one fst

@[simp] theorem snd_one : snd (1 : DualRing S) = 0 := rfl

@[simp] theorem fst_zero : fst (0 : DualRing S) = 0 := map_zero fst

@[simp] theorem snd_zero : snd (0 : DualRing S) = 0 := map_zero snd

@[simp] theorem fst_sub (x y : DualRing S) : fst (x - y) = fst x - fst y := map_sub fst x y

@[simp] theorem snd_sub (x y : DualRing S) : snd (x - y) = snd x - snd y := map_sub snd x y

theorem ext {x y : DualRing S} (h₁ : fst x = fst y) (h₂ : snd x = snd y) : x = y :=
  TrivSqZeroExt.ext h₁ h₂

theorem algebraMap_fst_add_snd_smul_eps (x : DualRing S) :
    algebraMap S (DualRing S) (fst x) + snd x • eps = x :=
  ext (by simp) (by simp)

theorem eps_mul_algebraMap (s : S) : eps * algebraMap S (DualRing S) s = s • eps := by
  rw [mul_comm, ← Algebra.smul_def]

/-- `a + bε`. -/
def mk (a b : S) : DualRing S := algebraMap S (DualRing S) a + b • eps

@[simp] theorem fst_mk (a b : S) : fst (mk a b) = a := by simp [mk]

@[simp] theorem snd_mk (a b : S) : snd (mk a b) = b := by simp [mk]

section Algebra

variable {R : Type*} [CommRing R] [Algebra R S]

/-- For an `R`-algebra `S`, the `R`-algebra structure on `S[ε]` through `S → S[ε]`. -/
instance (priority := 900) instAlgebraBase : Algebra R (DualRing S) :=
  Algebra.compHom (DualRing S) (algebraMap R S)

instance : IsScalarTower R S (DualRing S) := IsScalarTower.of_algebraMap_eq fun _ => rfl

@[simp] theorem fst_algebraMap' (r : R) :
    fst (algebraMap R (DualRing S) r) = algebraMap R S r := rfl

@[simp] theorem snd_algebraMap' (r : R) : snd (algebraMap R (DualRing S) r) = 0 := rfl

/-- The inclusion `S → S[ε]` as an `R`-algebra homomorphism. -/
abbrev inl : S →ₐ[R] DualRing S := IsScalarTower.toAlgHom R S (DualRing S)

/-- The projection `S[ε] → S`, `a + bε ↦ a`, as an `R`-algebra homomorphism. -/
abbrev fstR : DualRing S →ₐ[R] S := fst.restrictScalars R

variable {T : Type*} [CommRing T] [Algebra R T]

/-- The map `S[ε] → T[ε]`, `a + bε ↦ f(a) + f(b)ε`, induced by `f : S → T`. -/
def map (f : S →ₐ[R] T) : DualRing S →ₐ[R] DualRing T where
  toFun x := mk (f (fst x)) (f (snd x))
  map_one' := ext (by simp) (by simp)
  map_mul' x y := ext (by simp) (by simp)
  map_zero' := ext (by simp) (by simp)
  map_add' x y := ext (by simp) (by simp)
  commutes' r := ext (by simp) (by simp)

@[simp] theorem fst_map (f : S →ₐ[R] T) (x : DualRing S) : fst (map f x) = f (fst x) :=
  fst_mk _ _

@[simp] theorem snd_map (f : S →ₐ[R] T) (x : DualRing S) : snd (map f x) = f (snd x) :=
  snd_mk _ _

end Algebra

/-- The `S`-algebra endomorphism `a + bε ↦ a + cbε` of `S[ε]`. -/
def scale (c : S) : DualRing S →ₐ[S] DualRing S where
  toFun x := mk (fst x) (c * snd x)
  map_one' := ext (by simp) (by simp)
  map_mul' x y := ext (by simp) (by simp; ring)
  map_zero' := ext (by simp) (by simp)
  map_add' x y := ext (by simp) (by simp; ring)
  commutes' r := ext (by simp) (by simp)

@[simp] theorem fst_scale (c : S) (x : DualRing S) : fst (scale c x) = fst x := fst_mk _ _

@[simp] theorem snd_scale (c : S) (x : DualRing S) : snd (scale c x) = c * snd x := snd_mk _ _

end DualRing

namespace AlgebraInvolution

attribute [local instance 100] LieRing.ofAssociativeRing

open DualRing

variable {R : Type u} {A : Type v} [CommRing R] [Ring A] [Algebra R A]

/-! ## First-order points -/

section TangentPoint

variable (σ : AlgebraInvolution R A) {S : Type*} [CommRing S] [Algebra R S]

/-- The inclusion `S ⊗_R A → S[ε] ⊗_R A` induced by `S → S[ε]`. -/
abbrev dualInclusion : S ⊗[R] A →ₐ[R] DualRing S ⊗[R] A :=
  changeCoefficients (A := A) (DualRing.inl (R := R))

theorem eps_smul_mul_eps_smul (a b : DualRing S ⊗[R] A) :
    ((eps : DualRing S) • a) * ((eps : DualRing S) • b) = 0 := by
  rw [smul_mul_smul_comm, eps_mul_eps, zero_smul]

theorem one_add_eps_smul_mul_one_sub (a : DualRing S ⊗[R] A) :
    (1 + (eps : DualRing S) • a) * (1 - (eps : DualRing S) • a) = 1 := by
  rw [mul_sub, add_mul, add_mul, one_mul, one_mul, mul_one, eps_smul_mul_eps_smul]
  abel

theorem one_sub_eps_smul_mul_one_add (a : DualRing S ⊗[R] A) :
    (1 - (eps : DualRing S) • a) * (1 + (eps : DualRing S) • a) = 1 := by
  rw [sub_mul, mul_add, mul_add, one_mul, mul_one, one_mul, eps_smul_mul_eps_smul]
  abel

theorem one_add_smul_eps_mul_one_sub (c : S) :
    (1 + c • eps : DualRing S) * (1 - c • eps) = 1 := by
  rw [mul_sub, add_mul, add_mul, one_mul, one_mul, mul_one, smul_mul_smul_comm, eps_mul_eps,
    smul_zero]
  abel

theorem one_sub_smul_eps_mul_one_add (c : S) :
    (1 - c • eps : DualRing S) * (1 + c • eps) = 1 := by
  rw [sub_mul, mul_add, mul_add, one_mul, mul_one, one_mul, smul_mul_smul_comm, eps_mul_eps,
    smul_zero]
  abel

theorem dualInclusion_involution (X : S ⊗[R] A) :
    σ.baseChange (DualRing S) (dualInclusion X) = dualInclusion (σ.baseChange S X) :=
  (σ.changeCoefficients_involution _ X).symm

theorem eps_smul_dualInclusion_algebraMap (c : S) :
    (eps : DualRing S) • dualInclusion (algebraMap S (S ⊗[R] A) c) =
      algebraMap (DualRing S) (DualRing S ⊗[R] A) (c • eps) := by
  rw [changeCoefficients_scalar, Algebra.smul_def, ← _root_.map_mul]
  congr 1
  exact eps_mul_algebraMap c

/-- `(1 + εX)(1 + εX)* = 1 + ε c` when `X + X* = c · 1`. -/
theorem tangent_mem_similitudes (X : S ⊗[R] A) (c : S)
    (h : X + σ.baseChange S X = algebraMap S (S ⊗[R] A) c) :
    (1 + (eps : DualRing S) • dualInclusion X) *
        σ.baseChange (DualRing S) (1 + (eps : DualRing S) • dualInclusion X) =
      algebraMap (DualRing S) (DualRing S ⊗[R] A) (1 + c • eps) := by
  have h' : σ.baseChange S X + X = algebraMap S (S ⊗[R] A) c := by rw [add_comm]; exact h
  rw [(σ.baseChange (DualRing S)).apply_add, (σ.baseChange (DualRing S)).apply_one,
    (σ.baseChange (DualRing S)).apply_smul, dualInclusion_involution, add_mul, mul_add,
    mul_add, one_mul, one_mul, mul_one, eps_smul_mul_eps_smul, add_zero, add_assoc, ← smul_add,
    ← _root_.map_add, h', eps_smul_dualInclusion_algebraMap, _root_.map_add, _root_.map_one]

/-- **The first-order point** `1 + εX` of the similitude group over the dual numbers `S[ε]`,
with multiplier `1 + εc`, for `X ∈ S ⊗_R A` with `X + X* = c · 1`. -/
def tangentPoint (X : S ⊗[R] A) (c : S)
    (h : X + σ.baseChange S X = algebraMap S (S ⊗[R] A) c) : σ.Points (DualRing S) :=
  ⟨(⟨1 + (eps : DualRing S) • dualInclusion X, 1 - (eps : DualRing S) • dualInclusion X,
      one_add_eps_smul_mul_one_sub _, one_sub_eps_smul_mul_one_add _⟩,
    ⟨1 + c • eps, 1 - c • eps, one_add_smul_eps_mul_one_sub c, one_sub_smul_eps_mul_one_add c⟩),
    ((σ.baseChange (DualRing S)).mem_similitudes_iff _).mpr
      (σ.tangent_mem_similitudes X c h)⟩

@[simp] theorem tangentPoint_coe (X : S ⊗[R] A) (c : S)
    (h : X + σ.baseChange S X = algebraMap S (S ⊗[R] A) c) :
    ((σ.tangentPoint X c h).1.1 : DualRing S ⊗[R] A) = 1 + (eps : DualRing S) • dualInclusion X :=
  rfl

@[simp] theorem tangentPoint_multiplier (X : S ⊗[R] A) (c : S)
    (h : X + σ.baseChange S X = algebraMap S (S ⊗[R] A) c) :
    ((σ.tangentPoint X c h).1.2 : DualRing S) = 1 + c • eps :=
  rfl

theorem changeCoefficients_fstR_eps_smul (a : DualRing S ⊗[R] A) :
    changeCoefficients (A := A) (fstR (R := R)) ((eps : DualRing S) • a) = 0 := by
  rw [Algebra.smul_def, _root_.map_mul, Algebra.TensorProduct.algebraMap_apply,
    changeCoefficients_tmul]
  simp

/-- The first-order point reduces to `1` modulo `ε`. -/
theorem pointsMap_fstR_tangentPoint (X : S ⊗[R] A) (c : S)
    (h : X + σ.baseChange S X = algebraMap S (S ⊗[R] A) c) :
    σ.pointsMap (fstR (R := R)) (σ.tangentPoint X c h) = 1 := by
  apply Subtype.ext
  apply Prod.ext
  · apply Units.ext
    change changeCoefficients (A := A) (fstR (R := R)) (1 + (eps : DualRing S) • dualInclusion X) = 1
    rw [_root_.map_add, _root_.map_one, changeCoefficients_fstR_eps_smul, add_zero]
  · apply Units.ext
    change fst (1 + c • (eps : DualRing S)) = 1
    simp

end TangentPoint

/-! ## The `ε`-decomposition of `S[ε] ⊗_R W` -/

section DualMaps

variable {S : Type*} [CommRing S] [Algebra R S]
variable (W : Type w) [AddCommGroup W] [Module R W]

/-- `S ⊗_R W → S[ε] ⊗_R W`, `s ⊗ w ↦ s ⊗ w`. -/
def dualIncl : S ⊗[R] W →ₗ[S] DualRing S ⊗[R] W :=
  TensorProduct.AlgebraTensorModule.rTensor R W (Algebra.linearMap S (DualRing S))

/-- `S ⊗_R W → S[ε] ⊗_R W`, `s ⊗ w ↦ sε ⊗ w`. -/
def dualEps : S ⊗[R] W →ₗ[S] DualRing S ⊗[R] W :=
  TensorProduct.AlgebraTensorModule.rTensor R W (LinearMap.toSpanSingleton S (DualRing S) eps)

/-- `S[ε] ⊗_R W → S ⊗_R W`, `(a + bε) ⊗ w ↦ a ⊗ w`. -/
def dualFst : DualRing S ⊗[R] W →ₗ[S] S ⊗[R] W :=
  TensorProduct.AlgebraTensorModule.rTensor R W fst.toLinearMap

/-- `S[ε] ⊗_R W → S ⊗_R W`, `(a + bε) ⊗ w ↦ b ⊗ w`. -/
def dualSnd : DualRing S ⊗[R] W →ₗ[S] S ⊗[R] W :=
  TensorProduct.AlgebraTensorModule.rTensor R W snd

variable {W}

@[simp] theorem dualIncl_tmul (s : S) (w : W) :
    dualIncl W (s ⊗ₜ[R] w) = algebraMap S (DualRing S) s ⊗ₜ[R] w := rfl
@[simp] theorem dualEps_tmul (s : S) (w : W) :
    dualEps W (s ⊗ₜ[R] w) = (s • (eps : DualRing S)) ⊗ₜ[R] w := rfl
@[simp] theorem dualFst_tmul (x : DualRing S) (w : W) :
    dualFst W (x ⊗ₜ[R] w) = fst x ⊗ₜ[R] w := rfl
@[simp] theorem dualSnd_tmul (x : DualRing S) (w : W) :
    dualSnd W (x ⊗ₜ[R] w) = snd x ⊗ₜ[R] w := rfl

theorem dualFst_dualIncl (y : S ⊗[R] W) : dualFst W (dualIncl W y) = y := by
  induction y using TensorProduct.inductionOn with
  | tmul s w => simp
  | add y z hy hz => rw [_root_.map_add, _root_.map_add, hy, hz]

theorem dualSnd_dualIncl (y : S ⊗[R] W) : dualSnd W (dualIncl W y) = 0 := by
  induction y using TensorProduct.inductionOn with
  | tmul s w => simp
  | add y z hy hz => rw [_root_.map_add, _root_.map_add, hy, hz, add_zero]

theorem dualFst_dualEps (y : S ⊗[R] W) : dualFst W (dualEps W y) = 0 := by
  induction y using TensorProduct.inductionOn with
  | tmul s w => simp
  | add y z hy hz => rw [_root_.map_add, _root_.map_add, hy, hz, add_zero]

theorem dualSnd_dualEps (y : S ⊗[R] W) : dualSnd W (dualEps W y) = y := by
  induction y using TensorProduct.inductionOn with
  | tmul s w => simp
  | add y z hy hz => rw [_root_.map_add, _root_.map_add, hy, hz]

theorem dualIncl_dualFst_add_dualEps_dualSnd (z : DualRing S ⊗[R] W) :
    dualIncl W (dualFst W z) + dualEps W (dualSnd W z) = z := by
  induction z using TensorProduct.inductionOn with
  | tmul x w =>
    rw [dualFst_tmul, dualSnd_tmul, dualIncl_tmul, dualEps_tmul, ← TensorProduct.add_tmul,
      algebraMap_fst_add_snd_smul_eps]
  | add y z hy hz =>
    calc dualIncl W (dualFst W (y + z)) + dualEps W (dualSnd W (y + z))
        = (dualIncl W (dualFst W y) + dualEps W (dualSnd W y)) +
            (dualIncl W (dualFst W z) + dualEps W (dualSnd W z)) := by
          simp only [_root_.map_add]
          abel
      _ = y + z := by rw [hy, hz]

theorem eps_smul_dualIncl (y : S ⊗[R] W) :
    (eps : DualRing S) • dualIncl W y = dualEps W y := by
  induction y using TensorProduct.inductionOn with
  | tmul s w =>
    rw [dualIncl_tmul, dualEps_tmul, TensorProduct.smul_tmul', smul_eq_mul, eps_mul_algebraMap]
  | add y z hy hz => rw [_root_.map_add, smul_add, hy, hz, _root_.map_add]

theorem eps_smul_dualEps (y : S ⊗[R] W) :
    (eps : DualRing S) • dualEps W y = 0 := by
  rw [← eps_smul_dualIncl, smul_smul, eps_mul_eps, zero_smul]

theorem rTensor_fstR_eq_dualFst (z : DualRing S ⊗[R] W) :
    ((fstR (R := R) : DualRing S →ₐ[R] S).toLinearMap.rTensor W) z = dualFst W z := by
  induction z using TensorProduct.inductionOn with
  | tmul x w => rfl
  | add y z hy hz => rw [_root_.map_add, _root_.map_add, hy, hz]

theorem rTensor_inl_eq_dualIncl (y : S ⊗[R] W) :
    ((DualRing.inl (R := R) : S →ₐ[R] DualRing S).toLinearMap.rTensor W) y = dualIncl W y := by
  induction y using TensorProduct.inductionOn with
  | tmul x w => rfl
  | add y z hy hz => rw [_root_.map_add, _root_.map_add, hy, hz]

end DualMaps

/-! ## Group-theoretic identities for first-order points -/

section PointIdentities

variable (σ : AlgebraInvolution R A) {S : Type*} [CommRing S] [Algebra R S]

/-- `(1 + εX)(1 + εY) = 1 + ε(X + Y)`. -/
theorem tangentPoint_mul (X Y : S ⊗[R] A) (c d : S)
    (hX : X + σ.baseChange S X = algebraMap S (S ⊗[R] A) c)
    (hY : Y + σ.baseChange S Y = algebraMap S (S ⊗[R] A) d)
    (hXY : (X + Y) + σ.baseChange S (X + Y) = algebraMap S (S ⊗[R] A) (c + d)) :
    σ.tangentPoint X c hX * σ.tangentPoint Y d hY = σ.tangentPoint (X + Y) (c + d) hXY := by
  apply Subtype.ext
  apply Prod.ext
  · apply Units.ext
    change (1 + (eps : DualRing S) • dualInclusion X) * (1 + (eps : DualRing S) • dualInclusion Y) =
      1 + (eps : DualRing S) • dualInclusion (X + Y)
    rw [mul_add, add_mul, add_mul, one_mul, one_mul, mul_one, eps_smul_mul_eps_smul, add_zero,
      _root_.map_add, smul_add, add_assoc]
  · apply Units.ext
    change (1 + c • (eps : DualRing S)) * (1 + d • eps) = 1 + (c + d) • eps
    rw [mul_add, add_mul, add_mul, one_mul, one_mul, mul_one, smul_mul_smul_comm, eps_mul_eps,
      smul_zero, add_zero, add_smul, add_assoc]

theorem dualInclusion_smul (a : S) (X : S ⊗[R] A) :
    dualInclusion (a • X) =
      algebraMap (DualRing S) (DualRing S ⊗[R] A) (algebraMap S (DualRing S) a) *
        dualInclusion X := by
  rw [Algebra.smul_def, _root_.map_mul, changeCoefficients_scalar]
  rfl

/-- Rescaling `ε` by `a` carries `1 + εX` to `1 + ε(aX)`. -/
theorem pointsMap_scale_tangentPoint (a : S) (X : S ⊗[R] A) (c : S)
    (h : X + σ.baseChange S X = algebraMap S (S ⊗[R] A) c)
    (h' : a • X + σ.baseChange S (a • X) = algebraMap S (S ⊗[R] A) (a * c)) :
    σ.pointsMap ((DualRing.scale a).restrictScalars R) (σ.tangentPoint X c h) =
      σ.tangentPoint (a • X) (a * c) h' := by
  have hcomp : (((DualRing.scale a).restrictScalars R).comp (DualRing.inl (R := R))) =
      (DualRing.inl (R := R) : S →ₐ[R] DualRing S) :=
    AlgHom.ext fun s => DualRing.ext (by simp) (by simp)
  have hι : changeCoefficients (A := A) ((DualRing.scale a).restrictScalars R)
      (dualInclusion X) = dualInclusion X := by
    rw [← AlgHom.comp_apply, ← changeCoefficients_comp, hcomp]
  apply Subtype.ext
  apply Prod.ext
  · apply Units.ext
    change changeCoefficients (A := A) ((DualRing.scale a).restrictScalars R)
        (1 + (eps : DualRing S) • dualInclusion X) = 1 + (eps : DualRing S) • dualInclusion (a • X)
    rw [_root_.map_add, _root_.map_one, Algebra.smul_def, _root_.map_mul, hι,
      Algebra.TensorProduct.algebraMap_apply, changeCoefficients_tmul, dualInclusion_smul,
      Algebra.smul_def, ← mul_assoc, ← _root_.map_mul, eps_mul_algebraMap,
      Algebra.TensorProduct.algebraMap_apply]
    congr 3
    exact DualRing.ext (by simp) (by simp)
  · apply Units.ext
    change DualRing.scale a (1 + c • (eps : DualRing S)) = 1 + (a * c) • eps
    exact DualRing.ext (by simp) (by simp [mul_comm])

variable {T : Type*} [CommRing T] [Algebra R T]

/-- A coefficient map `f : S → T` carries `1 + εX` to `1 + ε f(X)`. -/
theorem pointsMap_map_tangentPoint (f : S →ₐ[R] T) (X : S ⊗[R] A) (c : S)
    (h : X + σ.baseChange S X = algebraMap S (S ⊗[R] A) c)
    (h' : changeCoefficients f X + σ.baseChange T (changeCoefficients f X) =
      algebraMap T (T ⊗[R] A) (f c)) :
    σ.pointsMap (DualRing.map f) (σ.tangentPoint X c h) =
      σ.tangentPoint (changeCoefficients f X) (f c) h' := by
  have hcomp : (DualRing.map f).comp (DualRing.inl (R := R) : S →ₐ[R] DualRing S) =
      (DualRing.inl (R := R) : T →ₐ[R] DualRing T).comp f :=
    AlgHom.ext fun s => DualRing.ext (by simp) (by simp)
  have hι : changeCoefficients (A := A) (DualRing.map f) (dualInclusion X) =
      dualInclusion (changeCoefficients f X) := by
    rw [← AlgHom.comp_apply, ← changeCoefficients_comp, hcomp, changeCoefficients_comp,
      AlgHom.comp_apply]
  apply Subtype.ext
  apply Prod.ext
  · apply Units.ext
    change changeCoefficients (A := A) (DualRing.map f) (1 + (eps : DualRing S) • dualInclusion X) =
      1 + (eps : DualRing T) • dualInclusion (changeCoefficients f X)
    rw [_root_.map_add, _root_.map_one, Algebra.smul_def, _root_.map_mul, hι,
      Algebra.TensorProduct.algebraMap_apply, changeCoefficients_tmul, Algebra.smul_def,
      Algebra.TensorProduct.algebraMap_apply]
    congr 3
    exact DualRing.ext (by simp) (by simp)
  · apply Units.ext
    change DualRing.map f (1 + c • (eps : DualRing S)) = 1 + f c • eps
    exact DualRing.ext (by simp) (by simp)

/-- Conjugating `1 + εX` by a point `g` over `S` gives `1 + ε gXg⁻¹`. -/
theorem tangentPoint_conj (g : σ.Points S) (X : S ⊗[R] A) (c : S)
    (h : X + σ.baseChange S X = algebraMap S (S ⊗[R] A) c)
    (h' : (g.1.1 : S ⊗[R] A) * X * ((g.1.1⁻¹ : (S ⊗[R] A)ˣ) : S ⊗[R] A) +
        σ.baseChange S ((g.1.1 : S ⊗[R] A) * X * ((g.1.1⁻¹ : (S ⊗[R] A)ˣ) : S ⊗[R] A)) =
      algebraMap S (S ⊗[R] A) c) :
    σ.pointsMap (DualRing.inl (R := R)) g * σ.tangentPoint X c h *
        (σ.pointsMap (DualRing.inl (R := R)) g)⁻¹ =
      σ.tangentPoint ((g.1.1 : S ⊗[R] A) * X * ((g.1.1⁻¹ : (S ⊗[R] A)ˣ) : S ⊗[R] A)) c h' := by
  apply Subtype.ext
  apply Prod.ext
  · apply Units.ext
    change dualInclusion (g.1.1 : S ⊗[R] A) * (1 + (eps : DualRing S) • dualInclusion X) *
        dualInclusion ((g.1.1⁻¹ : (S ⊗[R] A)ˣ) : S ⊗[R] A) =
      1 + (eps : DualRing S) • dualInclusion
        ((g.1.1 : S ⊗[R] A) * X * ((g.1.1⁻¹ : (S ⊗[R] A)ˣ) : S ⊗[R] A))
    rw [mul_add, add_mul, mul_one, mul_smul_comm, smul_mul_assoc, ← _root_.map_mul,
      ← _root_.map_mul, ← _root_.map_mul, Units.mul_inv, _root_.map_one]
  · exact mul_inv_cancel_comm _ _

end PointIdentities

@[simp] theorem pointsAdjoint_coe {S : Type*} [CommRing S] [Algebra R S] (σ : AlgebraInvolution R A)
    (g : σ.Points S) (X : (σ.baseChange S).similitudeLieAlgebra) :
    ((σ.pointsAdjoint S g X : (σ.baseChange S).similitudeLieAlgebra) : S ⊗[R] A) =
      (g.1.1 : S ⊗[R] A) * X * ((g.1.1⁻¹ : (S ⊗[R] A)ˣ) : S ⊗[R] A) :=
  rfl

/-! ## The differential -/

namespace AlgebraicRepresentation

section Differential

variable {σ : AlgebraInvolution R A} {W : Type w} [AddCommGroup W] [Module R W]
  (ρ : σ.AlgebraicRepresentation W) {S : Type u} [CommRing S] [Algebra R S]

/-- **The derivative of `ρ` at `1`** in the direction `(X, c)`, `X + X* = c · 1`, over `S`: the
`ε`-coefficient of the action of the first-order point `1 + εX` on `S[ε] ⊗_R W`, so that
`ρ(1 + εX) y = y + ε dρ(X, c) y` for `y ∈ S ⊗_R W` (`act_tangentPoint_dualIncl`). -/
def tangentDifferential (X : S ⊗[R] A) (c : S)
    (h : X + σ.baseChange S X = algebraMap S (S ⊗[R] A) c) : Module.End S (S ⊗[R] W) :=
  dualSnd W ∘ₗ ((ρ.act (DualRing S) (σ.tangentPoint X c h)).toLinearMap.restrictScalars S) ∘ₗ
    dualIncl W

theorem tangentDifferential_apply (X : S ⊗[R] A) (c : S)
    (h : X + σ.baseChange S X = algebraMap S (S ⊗[R] A) c) (y : S ⊗[R] W) :
    ρ.tangentDifferential X c h y =
      dualSnd W (ρ.act (DualRing S) (σ.tangentPoint X c h) (dualIncl W y)) :=
  rfl

/-- `dρ(X, c)` depends only on `X` and `c`, not on the proof of `X + X* = c · 1`. -/
theorem tangentDifferential_congr {X X' : S ⊗[R] A} {c c' : S}
    (h : X + σ.baseChange S X = algebraMap S (S ⊗[R] A) c)
    (h' : X' + σ.baseChange S X' = algebraMap S (S ⊗[R] A) c') (hX : X = X') (hc : c = c') :
    ρ.tangentDifferential X c h = ρ.tangentDifferential X' c' h' := by
  subst hX hc
  rfl

/-- Modulo `ε`, `ρ(1 + εX)` is the identity, by naturality along `S[ε] → S`. -/
theorem dualFst_act_tangentPoint (X : S ⊗[R] A) (c : S)
    (h : X + σ.baseChange S X = algebraMap S (S ⊗[R] A) c) (y : S ⊗[R] W) :
    dualFst W (ρ.act (DualRing S) (σ.tangentPoint X c h) (dualIncl W y)) = y := by
  have hn := ρ.naturality (DualRing.fstR (R := R) (S := S)) (σ.tangentPoint X c h) (dualIncl W y)
  rw [σ.pointsMap_fstR_tangentPoint, _root_.map_one, rTensor_fstR_eq_dualFst,
    rTensor_fstR_eq_dualFst, dualFst_dualIncl] at hn
  exact hn.symm

/-- `ρ(1 + εX) y = y + ε dρ(X, c) y`. -/
theorem act_tangentPoint_dualIncl (X : S ⊗[R] A) (c : S)
    (h : X + σ.baseChange S X = algebraMap S (S ⊗[R] A) c) (y : S ⊗[R] W) :
    ρ.act (DualRing S) (σ.tangentPoint X c h) (dualIncl W y) =
      dualIncl W y + dualEps W (ρ.tangentDifferential X c h y) := by
  conv_lhs => rw [← dualIncl_dualFst_add_dualEps_dualSnd
    (ρ.act (DualRing S) (σ.tangentPoint X c h) (dualIncl W y))]
  rw [dualFst_act_tangentPoint]
  rfl

/-- `ρ(1 + εX)` fixes `ε (S ⊗_R W)`. -/
theorem act_tangentPoint_dualEps (X : S ⊗[R] A) (c : S)
    (h : X + σ.baseChange S X = algebraMap S (S ⊗[R] A) c) (y : S ⊗[R] W) :
    ρ.act (DualRing S) (σ.tangentPoint X c h) (dualEps W y) = dualEps W y := by
  rw [← eps_smul_dualIncl, LinearEquiv.map_smul, act_tangentPoint_dualIncl, smul_add,
    eps_smul_dualEps, add_zero]

/-- **Additivity**: `dρ(X + Y, c + d) = dρ(X, c) + dρ(Y, d)`, from
`(1 + εX)(1 + εY) = 1 + ε(X + Y)`. -/
theorem tangentDifferential_add {X Y Z : S ⊗[R] A} {c d e : S}
    (hX : X + σ.baseChange S X = algebraMap S (S ⊗[R] A) c)
    (hY : Y + σ.baseChange S Y = algebraMap S (S ⊗[R] A) d)
    (hZ : Z + σ.baseChange S Z = algebraMap S (S ⊗[R] A) e) (hZXY : Z = X + Y)
    (he : e = c + d) :
    ρ.tangentDifferential Z e hZ = ρ.tangentDifferential X c hX + ρ.tangentDifferential Y d hY := by
  subst hZXY he
  apply LinearMap.ext
  intro y
  rw [LinearMap.add_apply, tangentDifferential_apply, ← σ.tangentPoint_mul X Y c d hX hY hZ,
    _root_.map_mul, LinearEquiv.mul_apply, act_tangentPoint_dualIncl, _root_.map_add,
    act_tangentPoint_dualIncl, act_tangentPoint_dualEps]
  simp only [_root_.map_add, dualSnd_dualIncl, dualSnd_dualEps, zero_add]

theorem rTensor_scale_dualIncl (a : S) (y : S ⊗[R] W) :
    (((DualRing.scale a).restrictScalars R : DualRing S →ₐ[R] DualRing S).toLinearMap.rTensor W)
      (dualIncl W y) = dualIncl W y := by
  induction y using TensorProduct.inductionOn with
  | tmul s w =>
    change (DualRing.scale a (algebraMap S (DualRing S) s)) ⊗ₜ[R] w = _
    rw [AlgHom.commutes]
    rfl
  | add y z hy hz => rw [_root_.map_add, _root_.map_add, hy, hz]

theorem rTensor_scale_dualEps (a : S) (y : S ⊗[R] W) :
    (((DualRing.scale a).restrictScalars R : DualRing S →ₐ[R] DualRing S).toLinearMap.rTensor W)
      (dualEps W y) = dualEps W (a • y) := by
  induction y using TensorProduct.inductionOn with
  | tmul s w =>
    change (DualRing.scale a (s • (eps : DualRing S))) ⊗ₜ[R] w =
      dualEps W ((a • s) ⊗ₜ[R] w)
    rw [dualEps_tmul]
    congr 1
    exact DualRing.ext (by simp) (by simp; ring)
  | add y z hy hz => rw [_root_.map_add, _root_.map_add, hy, hz, smul_add, _root_.map_add]

/-- **`S`-linearity**: `dρ(aX, ac) = a dρ(X, c)`, from naturality along the rescaling
`a + bε ↦ a + abε` of `S[ε]`. -/
theorem tangentDifferential_smul (a : S) {X Z : S ⊗[R] A} {c e : S}
    (hX : X + σ.baseChange S X = algebraMap S (S ⊗[R] A) c)
    (hZ : Z + σ.baseChange S Z = algebraMap S (S ⊗[R] A) e) (hZX : Z = a • X)
    (he : e = a * c) :
    ρ.tangentDifferential Z e hZ = a • ρ.tangentDifferential X c hX := by
  subst hZX he
  apply LinearMap.ext
  intro y
  have hn := ρ.naturality ((DualRing.scale a).restrictScalars R) (σ.tangentPoint X c hX)
    (dualIncl W y)
  rw [σ.pointsMap_scale_tangentPoint a X c hX hZ, rTensor_scale_dualIncl,
    act_tangentPoint_dualIncl, act_tangentPoint_dualIncl, _root_.map_add, rTensor_scale_dualIncl,
    rTensor_scale_dualEps] at hn
  have h2 := congrArg (dualSnd W) hn
  rw [_root_.map_add, _root_.map_add, dualSnd_dualIncl, dualSnd_dualEps, dualSnd_dualEps,
    zero_add, zero_add] at h2
  rw [LinearMap.smul_apply]
  exact h2

theorem rTensor_map_dualIncl {T : Type*} [CommRing T] [Algebra R T] (f : S →ₐ[R] T)
    (y : S ⊗[R] W) :
    ((DualRing.map f).toLinearMap.rTensor W) (dualIncl W y) =
      dualIncl W (f.toLinearMap.rTensor W y) := by
  induction y using TensorProduct.inductionOn with
  | tmul s w =>
    change (DualRing.map f (algebraMap S (DualRing S) s)) ⊗ₜ[R] w =
      algebraMap T (DualRing T) (f s) ⊗ₜ[R] w
    congr 1
    exact DualRing.ext (by simp) (by simp)
  | add y z hy hz => simp only [_root_.map_add, hy, hz]

theorem rTensor_map_dualEps {T : Type*} [CommRing T] [Algebra R T] (f : S →ₐ[R] T)
    (y : S ⊗[R] W) :
    ((DualRing.map f).toLinearMap.rTensor W) (dualEps W y) =
      dualEps W (f.toLinearMap.rTensor W y) := by
  induction y using TensorProduct.inductionOn with
  | tmul s w =>
    change (DualRing.map f (s • (eps : DualRing S))) ⊗ₜ[R] w = (f s • (eps : DualRing T)) ⊗ₜ[R] w
    congr 1
    exact DualRing.ext (by simp) (by simp)
  | add y z hy hz => simp only [_root_.map_add, hy, hz]

/-- **Naturality of the differential** in the coefficients: for `f : S → T`,
`dρ(f X, f c) ∘ (f ⊗ 1) = (f ⊗ 1) ∘ dρ(X, c)`. -/
theorem tangentDifferential_map {T : Type u} [CommRing T] [Algebra R T] (f : S →ₐ[R] T)
    (X : S ⊗[R] A) (c : S) (h : X + σ.baseChange S X = algebraMap S (S ⊗[R] A) c)
    (h' : changeCoefficients f X + σ.baseChange T (changeCoefficients f X) =
      algebraMap T (T ⊗[R] A) (f c)) (y : S ⊗[R] W) :
    ρ.tangentDifferential (changeCoefficients f X) (f c) h' (f.toLinearMap.rTensor W y) =
      f.toLinearMap.rTensor W (ρ.tangentDifferential X c h y) := by
  have hn := ρ.naturality (DualRing.map f) (σ.tangentPoint X c h) (dualIncl W y)
  rw [σ.pointsMap_map_tangentPoint f X c h h', rTensor_map_dualIncl, act_tangentPoint_dualIncl,
    act_tangentPoint_dualIncl, _root_.map_add, rTensor_map_dualIncl, rTensor_map_dualEps] at hn
  have h2 := congrArg (dualSnd W) hn
  simp only [_root_.map_add, dualSnd_dualIncl, dualSnd_dualEps, zero_add] at h2
  exact h2

theorem act_pointsMap_inl_dualIncl (g : σ.Points S) (y : S ⊗[R] W) :
    ρ.act (DualRing S) (σ.pointsMap (DualRing.inl (R := R)) g) (dualIncl W y) =
      dualIncl W (ρ.act S g y) := by
  have hn := ρ.naturality (DualRing.inl (R := R) (S := S)) g y
  rw [rTensor_inl_eq_dualIncl, rTensor_inl_eq_dualIncl] at hn
  exact hn

theorem act_pointsMap_inl_dualEps (g : σ.Points S) (y : S ⊗[R] W) :
    ρ.act (DualRing S) (σ.pointsMap (DualRing.inl (R := R)) g) (dualEps W y) =
      dualEps W (ρ.act S g y) := by
  rw [← eps_smul_dualIncl, LinearEquiv.map_smul, act_pointsMap_inl_dualIncl, eps_smul_dualIncl]

theorem act_inv_apply_act {T : Type u} [CommRing T] [Algebra R T] (g : σ.Points T)
    (z : T ⊗[R] W) : ρ.act T g⁻¹ (ρ.act T g z) = z := by
  rw [← LinearEquiv.mul_apply, ← _root_.map_mul, inv_mul_cancel, _root_.map_one]
  rfl

/-- **Equivariance of the differential**: `dρ(g X g⁻¹, c) ∘ ρ(g) = ρ(g) ∘ dρ(X, c)` for a point
`g` over `S`. -/
theorem tangentDifferential_conj (g : σ.Points S) (X : S ⊗[R] A) (c : S)
    (h : X + σ.baseChange S X = algebraMap S (S ⊗[R] A) c)
    (h' : (g.1.1 : S ⊗[R] A) * X * ((g.1.1⁻¹ : (S ⊗[R] A)ˣ) : S ⊗[R] A) +
        σ.baseChange S ((g.1.1 : S ⊗[R] A) * X * ((g.1.1⁻¹ : (S ⊗[R] A)ˣ) : S ⊗[R] A)) =
      algebraMap S (S ⊗[R] A) c) (y : S ⊗[R] W) :
    ρ.tangentDifferential ((g.1.1 : S ⊗[R] A) * X * ((g.1.1⁻¹ : (S ⊗[R] A)ˣ) : S ⊗[R] A)) c h'
        (ρ.act S g y) =
      ρ.act S g (ρ.tangentDifferential X c h y) := by
  have key : ρ.act (DualRing S) (σ.tangentPoint
        ((g.1.1 : S ⊗[R] A) * X * ((g.1.1⁻¹ : (S ⊗[R] A)ˣ) : S ⊗[R] A)) c h')
        (dualIncl W (ρ.act S g y)) =
      dualIncl W (ρ.act S g y) + dualEps W (ρ.act S g (ρ.tangentDifferential X c h y)) := by
    rw [← σ.tangentPoint_conj g X c h h', ← _root_.map_inv (σ.pointsMap (DualRing.inl (R := R))) g,
      _root_.map_mul, _root_.map_mul, LinearEquiv.mul_apply, LinearEquiv.mul_apply,
      act_pointsMap_inl_dualIncl, act_inv_apply_act, act_tangentPoint_dualIncl, _root_.map_add,
      act_pointsMap_inl_dualIncl, act_pointsMap_inl_dualEps]
  rw [tangentDifferential_apply, key, _root_.map_add, dualSnd_dualIncl, dualSnd_dualEps,
    zero_add]

/-- **The differential preserves brackets**: `dρ(XY - YX, 0) = dρ(X, c) dρ(Y, d) - dρ(Y, d) dρ(X, c)`.
The proof differentiates the equivariance `tangentDifferential_conj` over `S[ε]` at the point
`g = 1 + εX`, which conjugates `Y` to `Y + ε(XY - YX)`. -/
theorem tangentDifferential_commutator {X Y : S ⊗[R] A} {c d : S}
    (hX : X + σ.baseChange S X = algebraMap S (S ⊗[R] A) c)
    (hY : Y + σ.baseChange S Y = algebraMap S (S ⊗[R] A) d)
    (hZ : (X * Y - Y * X) + σ.baseChange S (X * Y - Y * X) = algebraMap S (S ⊗[R] A) 0) :
    ρ.tangentDifferential (X * Y - Y * X) 0 hZ =
      ρ.tangentDifferential X c hX * ρ.tangentDifferential Y d hY -
        ρ.tangentDifferential Y d hY * ρ.tangentDifferential X c hX := by
  let ι : S →ₐ[R] DualRing S := DualRing.inl
  have hY' : changeCoefficients ι Y + σ.baseChange (DualRing S) (changeCoefficients ι Y) =
      algebraMap (DualRing S) (DualRing S ⊗[R] A) (ι d) := by
    rw [← changeCoefficients_involution, ← _root_.map_add, hY, changeCoefficients_scalar]
  have hZ' : changeCoefficients ι (X * Y - Y * X) +
      σ.baseChange (DualRing S) (changeCoefficients ι (X * Y - Y * X)) =
      algebraMap (DualRing S) (DualRing S ⊗[R] A) (ι 0) := by
    rw [← changeCoefficients_involution, ← _root_.map_add, hZ, changeCoefficients_scalar]
  have hZ0 : changeCoefficients ι (X * Y - Y * X) +
      σ.baseChange (DualRing S) (changeCoefficients ι (X * Y - Y * X)) =
      algebraMap (DualRing S) (DualRing S ⊗[R] A) 0 := by
    rw [hZ', _root_.map_zero]
  have hεZ : (eps : DualRing S) • changeCoefficients ι (X * Y - Y * X) +
      σ.baseChange (DualRing S) ((eps : DualRing S) • changeCoefficients ι (X * Y - Y * X)) =
      algebraMap (DualRing S) (DualRing S ⊗[R] A) (eps * 0) := by
    rw [(σ.baseChange (DualRing S)).apply_smul, ← smul_add, hZ0, mul_zero, _root_.map_zero,
      smul_zero]
  have hconj : ((σ.tangentPoint X c hX).1.1 : DualRing S ⊗[R] A) * changeCoefficients ι Y *
      (((σ.tangentPoint X c hX).1.1⁻¹ : (DualRing S ⊗[R] A)ˣ) : DualRing S ⊗[R] A) =
      changeCoefficients ι Y + (eps : DualRing S) • changeCoefficients ι (X * Y - Y * X) := by
    change (1 + (eps : DualRing S) • changeCoefficients ι X) * changeCoefficients ι Y *
        (1 - (eps : DualRing S) • changeCoefficients ι X) = _
    have e1 : (eps : DualRing S) • changeCoefficients ι X * changeCoefficients ι Y *
        ((eps : DualRing S) • changeCoefficients ι X) = 0 := by
      rw [smul_mul_assoc, smul_mul_smul_comm, eps_mul_eps, zero_smul]
    rw [_root_.map_sub, _root_.map_mul, _root_.map_mul, add_mul, one_mul, mul_sub, mul_one,
      add_mul, e1, add_zero, smul_mul_assoc, mul_smul_comm, smul_sub]
    abel
  have hc1 : ((σ.tangentPoint X c hX).1.1 : DualRing S ⊗[R] A) * changeCoefficients ι Y *
      (((σ.tangentPoint X c hX).1.1⁻¹ : (DualRing S ⊗[R] A)ˣ) : DualRing S ⊗[R] A) +
      σ.baseChange (DualRing S) (((σ.tangentPoint X c hX).1.1 : DualRing S ⊗[R] A) *
        changeCoefficients ι Y *
        (((σ.tangentPoint X c hX).1.1⁻¹ : (DualRing S ⊗[R] A)ˣ) : DualRing S ⊗[R] A)) =
      algebraMap (DualRing S) (DualRing S ⊗[R] A) (ι d) := by
    rw [hconj, (σ.baseChange (DualRing S)).apply_add, add_add_add_comm, hY', hεZ, mul_zero,
      _root_.map_zero, add_zero]
  have hEq : ρ.tangentDifferential (((σ.tangentPoint X c hX).1.1 : DualRing S ⊗[R] A) *
        changeCoefficients ι Y *
        (((σ.tangentPoint X c hX).1.1⁻¹ : (DualRing S ⊗[R] A)ˣ) : DualRing S ⊗[R] A)) (ι d) hc1 =
      ρ.tangentDifferential (changeCoefficients ι Y) (ι d) hY' +
        (eps : DualRing S) • ρ.tangentDifferential (changeCoefficients ι (X * Y - Y * X)) 0 hZ0 := by
    rw [ρ.tangentDifferential_add hY' hεZ hc1 hconj (by rw [mul_zero, add_zero]),
      ρ.tangentDifferential_smul eps hZ0 hεZ rfl rfl]
  have hYn : ∀ w : S ⊗[R] W, ρ.tangentDifferential (changeCoefficients ι Y) (ι d) hY'
      (dualIncl W w) = dualIncl W (ρ.tangentDifferential Y d hY w) := by
    intro w
    have := ρ.tangentDifferential_map ι Y d hY hY' w
    rwa [rTensor_inl_eq_dualIncl, rTensor_inl_eq_dualIncl] at this
  have hZn : ∀ w : S ⊗[R] W, ρ.tangentDifferential (changeCoefficients ι (X * Y - Y * X)) 0 hZ0
      (dualIncl W w) = dualIncl W (ρ.tangentDifferential (X * Y - Y * X) 0 hZ w) := by
    intro w
    rw [ρ.tangentDifferential_congr hZ0 hZ' rfl (_root_.map_zero ι).symm]
    have := ρ.tangentDifferential_map ι (X * Y - Y * X) 0 hZ hZ' w
    rwa [rTensor_inl_eq_dualIncl, rTensor_inl_eq_dualIncl] at this
  have hYe : ∀ w : S ⊗[R] W, ρ.tangentDifferential (changeCoefficients ι Y) (ι d) hY'
      (dualEps W w) = dualEps W (ρ.tangentDifferential Y d hY w) := by
    intro w
    rw [← eps_smul_dualIncl, LinearMap.map_smul, hYn, eps_smul_dualIncl]
  have hZi : ∀ w : S ⊗[R] W, (eps : DualRing S) •
      ρ.tangentDifferential (changeCoefficients ι (X * Y - Y * X)) 0 hZ0 (dualIncl W w) =
      dualEps W (ρ.tangentDifferential (X * Y - Y * X) 0 hZ w) := by
    intro w
    rw [hZn, eps_smul_dualIncl]
  have hZe : ∀ w : S ⊗[R] W, (eps : DualRing S) •
      ρ.tangentDifferential (changeCoefficients ι (X * Y - Y * X)) 0 hZ0 (dualEps W w) = 0 := by
    intro w
    rw [← eps_smul_dualIncl, LinearMap.map_smul, hZn, eps_smul_dualIncl, eps_smul_dualEps]
  apply LinearMap.ext
  intro y
  have hc := ρ.tangentDifferential_conj (σ.tangentPoint X c hX) (changeCoefficients ι Y) (ι d)
    hY' hc1 (dualIncl W y)
  rw [hEq, act_tangentPoint_dualIncl, LinearMap.add_apply, _root_.map_add, _root_.map_add,
    LinearMap.smul_apply, LinearMap.smul_apply, hYn, hYe, hZi, hZe, add_zero,
    act_tangentPoint_dualIncl] at hc
  have h2 := congrArg (dualSnd W) hc
  simp only [_root_.map_add, dualSnd_dualIncl, dualSnd_dualEps, zero_add] at h2
  rw [LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply]
  exact eq_sub_of_add_eq' h2

variable (S) in
/-- **The differential of `ρ`** over `S`, `dρ : 𝔤(S) → End_S(S ⊗_R W)` on the Lie algebra
`𝔤(S) = {X ∈ S ⊗_R A : X + X* ∈ S · 1}` of the similitude group, when `S → S ⊗_R A` is injective
(so that `X` determines `c` with `X + X* = c · 1`): `ρ(1 + εX) y = y + ε dρ(X) y` on
`S[ε] ⊗_R W`. It is a homomorphism of Lie algebras over `S`. -/
def differential (hS : Function.Injective (algebraMap S (S ⊗[R] A))) :
    (σ.baseChange S).similitudeLieAlgebra →ₗ⁅S⁆ Module.End S (S ⊗[R] W) where
  toFun X := ρ.tangentDifferential (X : S ⊗[R] A) ((σ.baseChange S).lieMultiplier hS X)
    ((σ.baseChange S).add_apply_eq_lieMultiplier hS X)
  map_add' X Y := ρ.tangentDifferential_add _ _ _ rfl (_root_.map_add _ X Y)
  map_smul' a X := ρ.tangentDifferential_smul a _ _ rfl (by rw [map_smul, smul_eq_mul])
  map_lie' {X Y} := by
    have hZ : ((X : S ⊗[R] A) * Y - Y * X) + σ.baseChange S ((X : S ⊗[R] A) * Y - Y * X) =
        algebraMap S (S ⊗[R] A) 0 := by
      rw [_root_.map_zero]
      exact (σ.baseChange S).commutator_add_apply
        ((σ.baseChange S).add_apply_eq_lieMultiplier hS X)
        ((σ.baseChange S).add_apply_eq_lieMultiplier hS Y)
    rw [ρ.tangentDifferential_congr _ hZ (by rw [LieSubalgebra.coe_bracket,
      LieRing.of_associative_ring_bracket]) ((σ.baseChange S).lieMultiplier_lie hS X Y),
      ρ.tangentDifferential_commutator _ _ hZ, LieRing.of_associative_ring_bracket]

theorem differential_apply (hS : Function.Injective (algebraMap S (S ⊗[R] A)))
    (X : (σ.baseChange S).similitudeLieAlgebra) :
    ρ.differential S hS X = ρ.tangentDifferential (X : S ⊗[R] A)
      ((σ.baseChange S).lieMultiplier hS X) ((σ.baseChange S).add_apply_eq_lieMultiplier hS X) :=
  rfl

/-- `ρ(1 + εX) y = y + ε dρ(X) y`. -/
theorem act_tangentPoint_differential (hS : Function.Injective (algebraMap S (S ⊗[R] A)))
    (X : (σ.baseChange S).similitudeLieAlgebra) (y : S ⊗[R] W) :
    ρ.act (DualRing S) (σ.tangentPoint (X : S ⊗[R] A) ((σ.baseChange S).lieMultiplier hS X)
        ((σ.baseChange S).add_apply_eq_lieMultiplier hS X)) (dualIncl W y) =
      dualIncl W y + dualEps W (ρ.differential S hS X y) :=
  ρ.act_tangentPoint_dualIncl _ _ _ y

/-- **Equivariance**: `ρ(g) dρ(X) ρ(g)⁻¹ = dρ(Ad(g) X)` for a point `g` over `S`. -/
theorem differential_pointsAdjoint (hS : Function.Injective (algebraMap S (S ⊗[R] A)))
    (g : σ.Points S) (X : (σ.baseChange S).similitudeLieAlgebra) (y : S ⊗[R] W) :
    ρ.differential S hS (σ.pointsAdjoint S g X) (ρ.act S g y) =
      ρ.act S g (ρ.differential S hS X y) := by
  have hcoe : ((σ.pointsAdjoint S g X : (σ.baseChange S).similitudeLieAlgebra) : S ⊗[R] A) =
      (g.1.1 : S ⊗[R] A) * X * ((g.1.1⁻¹ : (S ⊗[R] A)ˣ) : S ⊗[R] A) := rfl
  have h1 : (g.1.1 : S ⊗[R] A) * X * ((g.1.1⁻¹ : (S ⊗[R] A)ˣ) : S ⊗[R] A) +
      σ.baseChange S ((g.1.1 : S ⊗[R] A) * X * ((g.1.1⁻¹ : (S ⊗[R] A)ˣ) : S ⊗[R] A)) =
      algebraMap S (S ⊗[R] A) ((σ.baseChange S).lieMultiplier hS X) := by
    rw [apply_conj_of_mem_similitudes (τ := σ.baseChange S) g, ← add_mul, ← mul_add,
      (σ.baseChange S).add_apply_eq_lieMultiplier hS X, ← Algebra.commutes, mul_assoc,
      Units.mul_inv, mul_one]
  have hc : (σ.baseChange S).lieMultiplier hS (σ.pointsAdjoint S g X) =
      (σ.baseChange S).lieMultiplier hS X :=
    (σ.baseChange S).lieMultiplier_eq hS _ (hcoe ▸ h1)
  rw [differential_apply, differential_apply,
    ρ.tangentDifferential_congr _ h1 hcoe hc]
  exact ρ.tangentDifferential_conj g X _ _ h1 y

end Differential

end AlgebraicRepresentation

/-! ## The Lie algebra in the tower `ℚ ⊆ L ⊆ S` -/

section Tower

variable {A : Type v} [Ring A] [Algebra ℚ A] (σ : AlgebraInvolution ℚ A)
variable (L : Type u) [Field L] [Algebra ℚ L]
variable (S : Type u) [CommRing S] [Algebra ℚ S] [Algebra L S]

/-- `towerMap` carries the Lie algebra of `σ` over `S` into that of `σ ⊗ L` over `S`. -/
theorem towerMap_mem_similitudeLieAlgebra {X : S ⊗[ℚ] A}
    (hX : X ∈ (σ.baseChange S).similitudeLieAlgebra) :
    towerMap L S X ∈ ((σ.baseChange L).baseChange S).similitudeLieAlgebra := by
  obtain ⟨c, hc⟩ := hX
  exact ⟨c, by rw [← towerMap_involution, ← _root_.map_add, hc, towerMap_scalar]⟩

/-- The Lie algebra homomorphism `𝔤(S) → 𝔤_L(S)` induced by `towerMap`,
`S ⊗_ℚ A → S ⊗_L (L ⊗_ℚ A)`, from the Lie algebra of the similitude group of `σ` over `S` to
that of the similitude group of `σ ⊗ L` over `S`. -/
def towerLie :
    (σ.baseChange S).similitudeLieAlgebra →ₗ⁅S⁆
      ((σ.baseChange L).baseChange S).similitudeLieAlgebra where
  toFun X := ⟨towerMap L S (X : S ⊗[ℚ] A), towerMap_mem_similitudeLieAlgebra σ L S X.2⟩
  map_add' X Y := Subtype.ext (_root_.map_add (towerMap L S) (X : S ⊗[ℚ] A) Y)
  map_smul' a X := Subtype.ext (map_smul (towerMap L S) a (X : S ⊗[ℚ] A))
  map_lie' {X Y} := by
    apply Subtype.ext
    change towerMap L S ((X : S ⊗[ℚ] A) * (Y : S ⊗[ℚ] A) - (Y : S ⊗[ℚ] A) * (X : S ⊗[ℚ] A)) =
      towerMap L S (X : S ⊗[ℚ] A) * towerMap L S (Y : S ⊗[ℚ] A) -
        towerMap L S (Y : S ⊗[ℚ] A) * towerMap L S (X : S ⊗[ℚ] A)
    rw [_root_.map_sub, _root_.map_mul, _root_.map_mul]

@[simp] theorem towerLie_coe (X : (σ.baseChange S).similitudeLieAlgebra) :
    ((towerLie σ L S X : ((σ.baseChange L).baseChange S).similitudeLieAlgebra) :
      S ⊗[L] (L ⊗[ℚ] A)) = towerMap L S (X : S ⊗[ℚ] A) :=
  rfl

/-- `towerLie` intertwines the adjoint actions along `towerPoints`. -/
theorem towerLie_pointsAdjoint (g : σ.Points S) (X : (σ.baseChange S).similitudeLieAlgebra) :
    towerLie σ L S (σ.pointsAdjoint S g X) =
      (σ.baseChange L).pointsAdjoint S (σ.towerPoints L S g) (towerLie σ L S X) := by
  apply Subtype.ext
  change towerMap L S ((g.1.1 : S ⊗[ℚ] A) * (X : S ⊗[ℚ] A) *
      ((g.1.1⁻¹ : (S ⊗[ℚ] A)ˣ) : S ⊗[ℚ] A)) =
    towerMap L S (g.1.1 : S ⊗[ℚ] A) * towerMap L S (X : S ⊗[ℚ] A) *
      towerMap L S ((g.1.1⁻¹ : (S ⊗[ℚ] A)ˣ) : S ⊗[ℚ] A)
  rw [_root_.map_mul, _root_.map_mul]

end Tower

end AlgebraInvolution

end Langlands.Shimura
