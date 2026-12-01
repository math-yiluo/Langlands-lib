import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.FieldTheory.IsSepClosed
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import WeilConjectures.AlgebraicGeometry.Sites.Kummer
import WeilConjectures.AlgebraicGeometry.Morphisms.UniversalHomeomorphism.Algebra
import WeilConjectures.SixFunctors.Etale.UpperLowerStar.TopologicalInvariance
import WeilConjectures.ConstructibleSheaf.Defs
import Langlands.Cohomology.EtaleFiniteness.ConstructibleDevissage

/-!
# From algebraically closed to separably closed base fields

For a separably closed field `K` with algebraic closure `K̄`, the base change
`X ×_K K̄ ⟶ X` of a `K`-scheme `X` is a universal homeomorphism (`K̄ / K` is purely
inseparable), and a universal homeomorphism induces isomorphisms on étale cohomology
(topological invariance of étale cohomology, Stacks Project, Tag 03SI, available as
`AlgebraicGeometry.Etale.cohomologyEquiv` in the weil-conjectures package). This module uses
it to deduce finiteness of the étale cohomology of the constant sheaves `ℤ/ℓ` on schemes proper
over `K` from the same finiteness on schemes proper over algebraically closed fields.

## Main statement

- `Langlands.Cohomology.finite_H_constantZMod_of_isSepClosed`.
-/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry
open scoped AlgebraicGeometry.Etale

universe u

set_option autoImplicit false

namespace Langlands.Cohomology

/-- **Passing to the algebraic closure.** Suppose that for every algebraically closed field `k`
in universe `u`, every scheme `Y` proper over `k` and every prime `ℓ`, the étale cohomology
groups of `Y` with coefficients in the constant sheaf `ℤ/ℓ` are finite. Then the same holds for
every scheme `X` proper over a separably closed field `K`: the projection
`X ×_K K̄ ⟶ X` is a universal homeomorphism, so it identifies the cohomology of `ℤ/ℓ` on `X`
with that on the proper `K̄`-scheme `X ×_K K̄`. -/
theorem finite_H_constantZMod_of_isSepClosed
    (h : ∀ (k : Type u) [Field k] [IsAlgClosed k] (Y : Scheme.{u}) (g : Y ⟶ Spec (.of k)),
      IsProper g → ∀ ℓ : ℕ, ℓ.Prime → ∀ q : ℕ, Finite (Sheaf.H (Y.constantZMod ℓ) q))
    {K : Type u} [Field K] [IsSepClosed K] {X : Scheme.{u}} (f : X ⟶ Spec (.of K))
    [IsProper f] (ℓ : ℕ) (hℓ : ℓ.Prime) (q : ℕ) : Finite (Sheaf.H (X.constantZMod ℓ) q) := by
  let t : Spec (.of (AlgebraicClosure K)) ⟶ Spec (.of K) :=
    Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K)))
  have : IsUniversalHomeomorphism (pullback.fst f t) := inferInstance
  have hY := h (AlgebraicClosure K) _ (pullback.snd f t) inferInstance ℓ hℓ q
  let e : (Etale.upperStar AddCommGrpCat.{u + 1} (pullback.fst f t)).obj (X.constantZMod ℓ) ≅
      (pullback f t).constantZMod ℓ :=
    (Scheme.upperStarConstantSheafIso AddCommGrpCat.{u + 1} (pullback.fst f t)).app _
  have := finite_H_of_iso e.symm q hY
  exact Finite.of_injective _
    (Etale.cohomologyEquiv (pullback.fst f t) (X.constantZMod ℓ) q).injective

end Langlands.Cohomology
