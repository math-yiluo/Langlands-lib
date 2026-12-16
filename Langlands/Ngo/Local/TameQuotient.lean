import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.IsSepClosed
import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Topology.Algebra.Group.Quotient

/-! # Tame inertia on a geometric disc

Ngô, *Le lemme fondamental pour les algèbres de Lie*, printed pp. 47 and 102.
-/

set_option autoImplicit false
noncomputable section

universe u

namespace Langlands.Ngo.Local

variable (K : Type u) [Field K]

/-- The field of the chosen geometric generic point. -/
abbrev GeometricClosure := SeparableClosure (LaurentSeries K)

/-- Inertia on the geometric punctured disc, for algebraically closed `K`. -/
abbrev Inertia := Gal(GeometricClosure K/LaurentSeries K)

/-- The image of the disc parameter in the separable closure. -/
def parameter : GeometricClosure K :=
  algebraMap (LaurentSeries K) (GeometricClosure K) (PowerSeries.X : PowerSeries K)

/-- The inclusion of constants through the Laurent series field. -/
def constantMap : K →+* GeometricClosure K :=
  (algebraMap (LaurentSeries K) (GeometricClosure K)).comp (algebraMap K (LaurentSeries K))

theorem map_parameter (σ : Inertia K) : σ (parameter K) = parameter K :=
  σ.commutes _

theorem map_radical (σ : Inertia K) {n : ℕ} {x : GeometricClosure K}
    (hx : x ^ n = parameter K) : σ x ^ n = parameter K := by
  rw [← map_pow, hx, map_parameter]

/-- The kernel of the action on all prime-to-characteristic roots of `t`. -/
def wildInertia : Subgroup (Inertia K) where
  carrier := {σ | ∀ n : ℕ, (n : K) ≠ 0 → ∀ x : GeometricClosure K,
    x ^ n = parameter K → σ x = x}
  one_mem' := fun _ _ _ _ => rfl
  mul_mem' {σ δ} hσ hδ n hn x hx := by
    change σ (δ x) = x
    rw [hδ n hn x hx, hσ n hn x hx]
  inv_mem' {σ} hσ n hn x hx := by
    apply σ.injective
    rw [← AlgEquiv.mul_apply, mul_inv_cancel, hσ n hn x hx]
    rfl

instance wildInertia_normal : (wildInertia K).Normal where
  conj_mem σ hσ δ n hn x hx := by
    change δ (σ (δ⁻¹ x)) = x
    rw [hσ n hn _ (map_radical K δ⁻¹ hx), ← AlgEquiv.mul_apply, mul_inv_cancel]
    rfl

/-- The quotient detected by the prime-to-characteristic Kummer covers. -/
abbrev TameInertia := Inertia K ⧸ wildInertia K

/-- Restriction to the tame quotient. -/
def tameProjection : Inertia K →* TameInertia K := QuotientGroup.mk' (wildInertia K)

/-- The action of an inertia element at one Kummer level. -/
def ActsBy (σ : Inertia K) (n : ℕ) (ζ : K) : Prop :=
  ∀ x : GeometricClosure K, x ^ n = parameter K → σ x = constantMap K ζ * x

/-- Existence of a lift of a topological generator agreeing with a prescribed
primitive root at level `m` and its compatible powers at all divisors. -/
def TameGeneratorStatement : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] (m : ℕ) (_hm : (m : k) ≠ 0)
    (ζ : k) (_hζ : IsPrimitiveRoot ζ m),
    ∃ σ : Inertia k,
      Dense (Subgroup.zpowers (tameProjection k σ) : Set (TameInertia k)) ∧
      (∀ d : ℕ, d ∣ m → ActsBy k σ d (ζ ^ (m / d))) ∧
      (∀ n : ℕ, (n : k) ≠ 0 → ∃ ξ : k, IsPrimitiveRoot ξ n ∧ ActsBy k σ n ξ)

end Langlands.Ngo.Local
