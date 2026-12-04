# Schur's lemma for sigma-intertwiners

The module `Langlands.BaseChange.SigmaIntertwinerSchur` (namespace `Langlands.BaseChange`)
proves that sigma-intertwiners of an irreducible admissible representation are unique up to a
nonzero scalar.

## Statement

Let `F` and `E` be commutative rings with an `F`-algebra structure on `E` and a topology on
`E`, let `σ : E ≃ₐ[F] E` and `n : ℕ`, and let `P` be a complex representation of
`GL_n(E)` on `W`. A sigma-intertwiner `A : SigmaIntertwiner σ n P` is a linear automorphism
of `W` with `A ∘ P(g) = P(g^σ) ∘ A` for every `g`, where `g^σ` applies `σ` to each entry
(Henniart–Lemaire II.1.3).

`SigmaIntertwiner.exists_smul_toLinearMap`: if `P` is admissible and irreducible, then for any
two sigma-intertwiners `A` and `A'` of `P` there is a complex number `a ≠ 0` with
`A' = a • A` as linear maps.

## Proof

The composite `A⁻¹ ∘ A'` commutes with every `P(g)`, so it is an endomorphism of `P`. Schur's
lemma for irreducible admissible representations (`admissibleSchur_scalarEndomorphism`) makes
it multiplication by a scalar `a`, and applying `A` gives `A' = a • A`. An irreducible
representation is nonzero, so `W` has a nonzero vector `x`. If `a` were `0`, then `A' x = 0`
would contradict injectivity of `A'`.

## Sources

Sigma-intertwiners follow G. Henniart and B. Lemaire, *Changement de base et induction
automorphe pour GL(n) en caractéristique non nulle*, Mémoires de la Société Mathématique de
France 124 (2011), II.1.3 and II.2.7, literature ID
`provided-a0a5445aba86b871bcd83f08813de3234fddb463ff9bb3c9dfd60d2d2fcdae61`, as recorded in the
docstring of `SigmaIntertwiner` in `Langlands.BaseChange.TwistedCharacter`. The uniqueness up
to a scalar is Schur's lemma applied to `A⁻¹ ∘ A'`.
