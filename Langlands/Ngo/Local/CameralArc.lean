import Langlands.Ngo.GoodCharacteristic
import Langlands.Ngo.ToralQuotient
import Langlands.Ngo.Local.Monodromy
import Langlands.Ngo.Local.TameQuotient
import Mathlib.LinearAlgebra.Dual.Defs

/-! # Geometric cameral arcs and their tame conductors -/

set_option autoImplicit false
noncomputable section

universe u v w z

open scoped TensorProduct

namespace Langlands.Ngo.Local

variable (K : Type u) [Field K] {ι : Type v} {X : Type w} {Y : Type z}
  [AddCommGroup X] [AddCommGroup Y] (P : RootDatum ι X Y)

/-- Weyl action on the character lattice. -/
def characterAction : P.weylGroup →* (X ≃ₗ[ℤ] X) where
  toFun g := g.val.weightEquiv
  map_one' := by ext x; rfl
  map_mul' _ _ := by ext x; rfl

/-- The split toral Lie algebra with character lattice `X`. -/
abbrev toralLie (L : Type w) [AddCommGroup L] := Module.Dual K (K ⊗[ℤ] L)

/-- The contragredient action on the Lie algebra of the split torus. -/
def lieAction : P.weylGroup →* (toralLie K X ≃ₗ[K] toralLie K X) where
  toFun g := ((characterAction P g⁻¹).baseChange ℤ K X X).dualMap
  map_one' := by
    rw [inv_one, map_one, LinearEquiv.baseChange_one]
    rfl
  map_mul' g h := by
    rw [mul_inv_rev, map_mul, LinearEquiv.baseChange_mul]
    rfl

theorem lieAction_apply (g : P.weylGroup) (v : toralLie K X) (x : X) :
    lieAction K P g v (1 ⊗ₜ[ℤ] x) = v (1 ⊗ₜ[ℤ] (g⁻¹ • x)) := by
  change v (((characterAction P g⁻¹).baseChange ℤ K X X) (1 ⊗ₜ[ℤ] x)) = _
  rw [LinearEquiv.baseChange_tmul]
  rfl

/-- The constants act through the Laurent series field. -/
scoped instance closureAlgebra : Algebra K (GeometricClosure K) :=
  (constantMap K).toAlgebra

/-- Coefficients on the disc act through the fraction field. -/
scoped instance closureDiscAlgebra : Algebra (PowerSeries K) (GeometricClosure K) :=
  ((algebraMap (LaurentSeries K) (GeometricClosure K)).comp
    (algebraMap (PowerSeries K) (LaurentSeries K))).toAlgebra

scoped instance closureDiscTower :
    IsScalarTower (PowerSeries K) (LaurentSeries K) (GeometricClosure K) :=
  IsScalarTower.of_algebraMap_eq' (R := PowerSeries K) (S := LaurentSeries K)
    (A := GeometricClosure K) rfl

scoped instance closureConstantTower : IsScalarTower K (PowerSeries K) (GeometricClosure K) :=
  IsScalarTower.of_algebraMap_eq' (R := K) (S := PowerSeries K) (A := GeometricClosure K) rfl

theorem inertia_constants (σ : Inertia K) (k : K) :
    σ (algebraMap K (GeometricClosure K) k) = algebraMap K (GeometricClosure K) k :=
  σ.commutes (algebraMap K (LaurentSeries K) k)

variable {K P} [Finite ι]
  (a : toralInvariants K P →ₐ[K] PowerSeries K)

/-- Order of the pullback of the full root discriminant, used when it is nonzero. -/
def discriminantOrder : ℕ := (a (rootDiscriminant K P)).order.toNat

/-- A lift to the geometric generic point of the pulled back cameral cover. -/
def IsCameralLift (x : toralAlgebra K X →ₐ[K] GeometricClosure K) : Prop :=
  ∀ f : toralInvariants K P, x f.val =
    algebraMap (LaurentSeries K) (GeometricClosure K) (a f : LaurentSeries K)

/-- Inertia at a free cameral lift. -/
abbrev cameralMonodromy (P : RootDatum ι X Y)
    (x : toralAlgebra K X →ₐ[K] GeometricClosure K)
    (h : HasFreeOrbit (LaurentSeries K) (toralAction K P) x) :=
  monodromy (LaurentSeries K) (toralAction K P) x h

/-- The codimension of the full inertia fixed subspace. -/
def cameralConductor (P : RootDatum ι X Y)
    (x : toralAlgebra K X →ₐ[K] GeometricClosure K)
    (h : HasFreeOrbit (LaurentSeries K) (toralAction K P) x) : ℕ :=
  conductor (lieAction K P) (cameralMonodromy P x h)

/-- Generic lifts exist, form a free transitive Weyl orbit and yield tame
monodromy. Its conductor is independent of the lift and agrees with the defect
of any primitive rotation on the cover of degree `|W|`. -/
def CameralMonodromyStatement : Prop :=
  ∀ (K : Type u) [Field K] [IsAlgClosed K] (ι : Type v) [Finite ι]
    (X : Type w) (Y : Type z) [AddCommGroup X] [AddCommGroup Y]
    [Module.Free ℤ X] [Module.Finite ℤ X] [Module.Free ℤ Y] [Module.Finite ℤ Y]
    (P : RootDatum ι X Y) [P.IsReduced] (b : P.Base), GoodCharacteristic K b →
    ∀ (a : toralInvariants K P →ₐ[K] PowerSeries K), a (rootDiscriminant K P) ≠ 0 →
    (∃ x, IsCameralLift a x) ∧
    ∀ x, IsCameralLift a x → ∃ h : HasFreeOrbit (LaurentSeries K) (toralAction K P) x,
      let π := cameralMonodromy P x h
      IsOpen (π.ker : Set (Inertia K)) ∧
      (∃! f : TameInertia K →* P.weylGroup, f.comp (tameProjection K) = π) ∧
      (∀ y, IsCameralLift a y → ∃! g : P.weylGroup, x.comp (toralAction K P g) = y) ∧
      (∀ y, IsCameralLift a y → ∀ h' : HasFreeOrbit (LaurentSeries K) (toralAction K P) y,
        cameralConductor P y h' = cameralConductor P x h) ∧
      ∀ (ζ : K), IsPrimitiveRoot ζ (Nat.card P.weylGroup) →
        (∃ σ : Inertia K, ActsBy K σ (Nat.card P.weylGroup) ζ) ∧
        ∀ σ : Inertia K, ActsBy K σ (Nat.card P.weylGroup) ζ →
          Subgroup.zpowers (π σ) = π.range ∧
          cameralConductor P x h = generatorConductor (lieAction K P) (π σ)

end Langlands.Ngo.Local
