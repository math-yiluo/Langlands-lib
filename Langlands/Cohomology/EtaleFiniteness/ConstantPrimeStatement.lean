import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.FieldTheory.IsAlgClosed.Basic
import WeilConjectures.AlgebraicGeometry.Sites.Kummer

/-!
# Finite étale cohomology of proper schemes with constant `ℤ/ℓ` coefficients

SGA 4, Exposé XIV (Artin), Corollaire 1.2: for a proper scheme `X` over a separably closed
field and a constructible torsion abelian sheaf `F` on `X`, every group `H^q(X, F)` is finite.

This file states the case of the constant sheaf `ℤ/ℓ`, for a prime `ℓ`, over an algebraically
closed field `k`, in two separate propositions:

* `Langlands.Cohomology.ProperConstantPrimeEtaleFinitenessStatement`: `ℓ` is invertible in `k`;
* `Langlands.Cohomology.ProperConstantCharEtaleFinitenessStatement`: `ℓ = p` is the
  characteristic of `k`.

The coefficient sheaf is `AlgebraicGeometry.Scheme.constantZMod`, the constant sheaf with value
`ULift (ZMod ℓ)` on the small étale site of `X`, valued in `AddCommGrpCat.{u + 1}`, and the
cohomology is Mathlib's `CategoryTheory.Sheaf.H`, the `Ext` groups from the constant sheaf `ℤ` in
the category of abelian sheaves. The file states the two propositions and does not prove them.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry

universe u

set_option autoImplicit false

namespace Langlands.Cohomology

/-- SGA 4 XIV, Corollaire 1.2, for the constant sheaf `ℤ/ℓ` with `ℓ` invertible in the base
field: if `X` is proper over `Spec k`, with `k` algebraically closed, and the prime `ℓ` is
nonzero in `k`, then every étale cohomology group `H^q(X, ℤ/ℓ)` is finite. -/
def ProperConstantPrimeEtaleFinitenessStatement {k : Type u} [Field k] [IsAlgClosed k]
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of k)) [IsProper f]
    (ℓ : ℕ) [Fact ℓ.Prime] : Prop :=
  (ℓ : k) ≠ 0 → ∀ q : ℕ, Finite (Sheaf.H (X.constantZMod ℓ) q)

/-- SGA 4 XIV, Corollaire 1.2, for the constant sheaf `ℤ/p` with `p` the characteristic of the
base field: if `X` is proper over `Spec k`, with `k` algebraically closed of characteristic the
prime `p`, then every étale cohomology group `H^q(X, ℤ/p)` is finite. -/
def ProperConstantCharEtaleFinitenessStatement {k : Type u} [Field k] [IsAlgClosed k]
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of k)) [IsProper f]
    (p : ℕ) [Fact p.Prime] [CharP k p] : Prop :=
  ∀ q : ℕ, Finite (Sheaf.H (X.constantZMod p) q)

end Langlands.Cohomology
