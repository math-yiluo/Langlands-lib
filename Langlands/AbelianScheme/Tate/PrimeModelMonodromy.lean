import Langlands.AbelianScheme.StrictHenselianEchelonTwoInertiaReduction

/-! # Prime-adic monodromy of an abelian scheme with a model

If an abelian scheme `A` over `S` is isomorphic to the base change along `j : S ⟶ T` of an
abelian scheme over `T`, and a prime `p` is invertible on `S` and on `T`, then every element of
the fundamental group of `S` whose image in the fundamental group of `T` is trivial acts
trivially on the rational `p`-adic Tate module of `A`. See `PrimeModelMonodromy.md`.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory AlgebraicGeometry
open Langlands.AlgebraicGeometry.FiniteEtale

namespace Langlands.AbelianScheme.Tate.PrimeAdic

variable {S T : Scheme.{u}} (j : S ⟶ T) {Ω : Type u} [Field Ω]
  (s : Spec (.of Ω) ⟶ S)
  (hs : ∀ Y : Cover S, Finite (Fiber s Y))
  (ht : ∀ Y : Cover T, Finite (Fiber (s ≫ j) Y))
  (htor : TorsionFiniteEtaleStatement.{u})
  {A : AbelianScheme S} {B : AbelianScheme T}
  (e : A ≅ (AbelianScheme.baseChange j).obj B)
  (p : ℕ) [Fact p.Prime]
  (huS : ∀ n : ℕ, IsUnit ((p ^ n : ℕ) : Γ(S, ⊤)))
  (huT : ∀ n : ℕ, IsUnit ((p ^ n : ℕ) : Γ(T, ⊤)))

include e huT in
/-- **Monodromy through a model.** An element of `π₁(S, s)` that maps to the identity of
`π₁(T, s ≫ j)` acts trivially on the rational `p`-adic Tate module of `A`. -/
theorem rationalMonodromyRepresentation_eq_one_of_model (σ : FundamentalGroup s hs)
    (hσ : fundamentalGroupMap j s (s ≫ j) rfl hs ht σ = 1) :
    rationalMonodromyRepresentation s hs htor A p huS σ = 1 := by
  apply LinearEquiv.ext
  intro x
  let B' := (AbelianScheme.baseChange j).obj B
  let q := rationalBaseChange j B (Over.mk s) p
  have hB' (y : Rational B' (Over.mk s) p) :
      rationalMonodromy s hs htor B' p huS σ y = y := by
    apply q.injective
    rw [rationalBaseChange_monodromy j s hs ht htor B p huT huS σ y]
    change rationalMonodromyRepresentation (s ≫ j) ht htor B p huT
      (fundamentalGroupMap j s (s ≫ j) rfl hs ht σ) (q y) = q y
    rw [hσ, map_one]
    rfl
  have hmap := rationalMonodromy_map s hs htor p huS e.hom σ x
  rw [hB'] at hmap
  have hinv := congrArg (rationalMap (Over.mk s) p e.inv) hmap
  have hcomp (z : Rational A (Over.mk s) p) :
      rationalMap (Over.mk s) p e.inv (rationalMap (Over.mk s) p e.hom z) = z := by
    rw [← LinearMap.comp_apply, ← rationalMap_comp, e.hom_inv_id, rationalMap_id]
    rfl
  rw [hcomp, hcomp] at hinv
  exact hinv.symm

end Langlands.AbelianScheme.Tate.PrimeAdic
