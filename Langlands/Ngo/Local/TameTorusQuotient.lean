import Langlands.Ngo.Local.CyclicLeadingTerm
import Langlands.Ngo.Local.TameLeading
import Mathlib.RepresentationTheory.Coinvariants

/-! # The component quotient of tame equivariant torus points -/

noncomputable section

namespace Langlands.Ngo.Local

open Langlands.LocalField.TameLaurent Multiplicative Representation

universe u v w z t

variable {K : Type u} {L : Type v} [Field K] [Field L]
  [Algebra (LaurentSeries K) L] [Algebra (PowerSeries K) L]
  [IsScalarTower (PowerSeries K) (LaurentSeries K) L]
  [FiniteDimensional (LaurentSeries K) L] {X : Type w} [AddCommGroup X]

/-- Torus points over a splitting field satisfying equivariance for the chosen generator. -/
def tameTorus (s : Module.End ℤ X) (σ : L ≃ₐ[LaurentSeries K] L) :
    Subgroup (Multiplicative X →* Lˣ) where
  carrier := {p | ∀ x, p (ofAdd (s x)) = Units.map σ.toMonoidHom (p (ofAdd x))}
  one_mem' := fun x => (map_one _).symm
  mul_mem' := fun {a b} ha hb x => by simp only [MonoidHom.mul_apply, ha x, hb x, map_mul]
  inv_mem' := fun {a} ha x => by simp only [MonoidHom.inv_apply, ha x, map_inv]

/-- All character values are integral units and their residual character kills torsion
in the quotient of the character lattice by generator differences. -/
def tameNeutral (c : Coordinates K L) (s : Module.End ℤ X) (p : Multiplicative X →* Lˣ) : Prop :=
  ∀ x, ∃ a, integralUnit K L a = p (ofAdd x) ∧
    ((∃ m : ℕ, 0 < m ∧ ∃ z, m • x = s z - z) → tameResidue c a = 1)

/-- The valuation and torsion character of `p` agree with those of a monomial norm. -/
def tameRepresents (c : Coordinates K L) (ζ : Kˣ) (s : Module.End ℤ X)
    (p : Multiplicative X →* Lˣ) (y : X →ₗ[ℤ] ℤ) : Prop :=
  let n := Module.finrank (LaurentSeries K) L
  (∀ x, (tameOrder c (p (ofAdd x))).toAdd = y (cyclicSum s n x)) ∧
    (∀ x, cyclicSum s n x = 0 → tameLeading c (p (ofAdd x)) = ζ ^ y (cyclicWeight s n x))

/-- Classification of the tame torus quotient by cocharacter coinvariants. The image of `g`
generates the action on cocharacters and is paired with `s` on characters. -/
def TameQuotientStatement : Prop :=
  ∀ {K : Type u} {L : Type v} [Field K] [Field L]
    [Algebra (LaurentSeries K) L] [Algebra (PowerSeries K) L]
    [IsScalarTower (PowerSeries K) (LaurentSeries K) L]
    [FiniteDimensional (LaurentSeries K) L] (c : Coordinates K L)
    (ζ : Kˣ) (σ : L ≃ₐ[LaurentSeries K] L),
    IsPrimitiveRoot (ζ : K) (Module.finrank (LaurentSeries K) L) → IsGenerator c ζ σ →
    ∀ {X : Type w} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
      (s : Module.End ℤ X), s ^ Module.finrank (LaurentSeries K) L = 1 →
      ∀ {I : Type z} [Group I] {Y : Type t} [AddCommGroup Y]
        (ρ : Representation ℤ I Y) (g : I) (e : Y ≃ₗ[ℤ] (X →ₗ[ℤ] ℤ)),
        (∀ i, ∃ j : ℕ, ρ i = ρ g ^ j) → (∀ y x, e (ρ g y) (s x) = e y x) →
        ∃! f : tameTorus s σ →* Multiplicative ρ.Coinvariants,
          Function.Surjective f ∧ (∀ p, f p = 1 ↔ tameNeutral c s p.val) ∧
          ∀ p y, f p = ofAdd (Coinvariants.mk ρ y) ↔ tameRepresents c ζ s p.val (e y)

end Langlands.Ngo.Local
