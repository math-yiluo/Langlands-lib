# `κ`-lifts of Galois-regular generic representations

The module `Langlands.BaseChange.CyclicInductionGaloisRegularLiftStatement`
defines Galois regularity of a family of block representations and states
Theorem 5.6 of Henniart–Herb together with the irreducibility step of its
proof:

- `IsGaloisRegularFamily σ₀ d B τ`, a predicate;
- `CyclicInductionGaloisRegularIrreducibilityStatement`, a proposition;
- `CyclicInductionGaloisRegularLiftStatement`, a proposition (HH 5.6).

The setting (`F`, `E`, `σ₀`, `d`, a positive rank `m`, `κ`, `b`, `e₀`, a
block shape `B = (m₁, …, m_r)` of `m`, the elements `e_a`, `h` with
`e₀ = h e₁ ⋯ e_r`) is that of `CyclicInductionParabolicLiftStatement`. The
rank is positive as in Henniart–Herb §2.1 and §4.6 and in
`CyclicInductionDiscreteSeriesLiftStatement`; for `m = 0` the genericity
conclusion, which reindexes along `r + 1 = md`, could not hold.

## Galois regularity

Henniart–Herb, 2.4 (printed p. 137), call a generic irreducible
representation `L(Δ₁, …, Δ_s)` of `GL_m(E)`, with segments `Δ_i`,
`Gal(E/F)`-regular if for all `i < j` and `σ ∈ Gal(E/F)` the segments `Δ_i`
and `σΔ_j` are not linked (2.2: linked means that neither contains the other
and their union is a segment). For an essentially square-integrable
representation `⟨Δ⟩` and `σ ∈ Gal(E/F)`, the representation `g ↦ ⟨Δ⟩(σ(g))`
is the essentially square-integrable representation of a Galois conjugate of
`Δ` (the Galois group acts on the classification, HH 2.4). By Zelevinsky,
Theorem 9.7 (a), the product `⟨Δ⟩ × ⟨Δ'⟩` is irreducible exactly when `Δ` and
`Δ'` are not linked; linkage is symmetric and the Galois group preserves it,
so the condition for `i < j` is the condition for all `i ≠ j`.

`IsGaloisRegularFamily σ₀ d B τ`, for representations `τ_a` of the blocks
`GL_{m_a}(E)`, requires: for all blocks `a ≠ b` and every `k < d`, the
normalized induction to `GL_{m_a + m_b}(E)` of `τ_a ⊗ (τ_b ∘ σ₀^k)`, from
the standard parabolic subgroup of type `(m_a, m_b)`
(`Shahidi.twoBlocks`, `Shahidi.pairFamily`), is irreducible. Here
`τ_b ∘ σ₀^k` is `τ_b` composed with the entrywise action `entrywiseAut`; as
`k` runs through `0, …, d - 1`, `σ₀^k` runs through `Gal(E/F)`. For
essentially square-integrable `τ_a = ⟨Δ_a⟩` this is HH's Galois regularity of
`L(Δ₁, …, Δ_r)`.

## The irreducibility step

`CyclicInductionGaloisRegularIrreducibilityStatement`: let `τ_a` be
irreducible essentially square-integrable (`IsEssentiallySquareIntegrable`)
representations of `GL_{m_a}(E)` forming a Galois-regular family, and `π_a`
irreducible admissible representations of `GL_{m_a d}(F)` with
`IsKappaLift b κ σ₀ e_a τ_a hτ_a π_a hπ_a A_a c_a`. Then the normalized
product `π₁ × ⋯ × π_r` of `GL_{md}(F)` (from the standard parabolic subgroup
of type `scaledBlockShape B d`) is irreducible and generic, the latter for
some nontrivial continuous unitary additive character, after the reindexing
along `r + 1 = md` used by `Whittaker.IsGeneric`, as in
`CyclicInductionDiscreteSeriesLiftStatement`.

This is the argument of Henniart–Herb in the proof of Theorem 5.6 (printed
p. 153): each `π_a` is the `κ`-lift of `τ_a` (a `κ`-lift is unique up to
isomorphism, HH 3.11, Corollary), hence of the form
`π'_a × κπ'_a × ⋯ × κ^{d_a - 1}π'_a` with essentially square-integrable
`π'_a` (Lemma 5.3, Corollary 2 of 5.3, Corollary of 5.5); by Corollaries 5.2
and of 5.5, a linkage between the segments of `κ^α π'_a` and `κ^β π'_b`
would give a linkage between the segment of `τ_a` and that of a Galois
conjugate of `τ_b`; so no two segments of `π₁ × ⋯ × π_r` are linked, and the
product is irreducible and generic (2.2, after Zelevinsky). The hypothesis on
the `e_a` makes them define the transfer factors of the blocks (HH 3.2–3.3).

## Theorem 5.6

`CyclicInductionGaloisRegularLiftStatement`: with the hypotheses of the
irreducibility step, the elements `e₀` and `h` with `e₀ = h e₁ ⋯ e_r`, and
the assumption that `τ = τ₁ × ⋯ × τ_r` is irreducible, the product
`π = π₁ × ⋯ × π_r` is irreducible and generic, and

```text
IsKappaLift b κ σ₀ e₀ τ hτ π hπ A (κ(h ε)⁻¹ · c₁ ⋯ c_r),
```

with `A = inducedKappaIntertwiner` (`A(f)(g) = κ(det g) (A₁ ⊗ ⋯ ⊗ A_r)(f(g))`)
and `ε = inductionBlockSign F B d`, as in
`CyclicInductionParabolicLiftStatement`.

Henniart–Herb state Theorem 5.6 for a generic Galois-regular `τ`, written
`I(τ₁ × ⋯ × τ_r)` with essentially square-integrable `τ_i` that have
`κ`-lifts `π_i`: the lift of `τ` is `I(π₁ × ⋯ × π_r)`, it is generic and
does not depend on `κ`. Their proof: by Proposition 4.6 it suffices that
`I(π₁ × ⋯ × π_r)` be irreducible, which is the irreducibility step. The
statement here takes `τ` in the form `τ₁ × ⋯ × τ_r` and adds the operator and
the constant of the lift from Henniart–Lemaire (2010), 3.7, Proposition;
the independence of `κ` is not part of it. The irreducibility of
`τ₁ × ⋯ × τ_r` is a hypothesis; for essentially square-integrable blocks it
also follows from Galois regularity by Zelevinsky, Theorem 9.7 (a).

The module `Langlands/BaseChange/CyclicInductionGaloisRegularLiftReduction.lean`
proves `CyclicInductionGaloisRegularLiftStatement` from
`CyclicInductionParabolicLiftStatement` and
`CyclicInductionGaloisRegularIrreducibilityStatement`. This module only
states the propositions.

## Sources

- G. Henniart and R. Herb, *Automorphic induction for GL(n) (over local
  non-archimedean fields)*, Duke Math. J. 78 (1995), 131–192.
  `henniart-herb-1995-induction`, SHA-256
  `5e753525048b08007d9605baa9019c8e792512887305ec2e39ae9c3bee6a963e`.
  2.1–2.4, printed pp. 136–137 (segments, linkage, generic representations,
  Galois regularity); 5.2–5.5, printed pp. 151–153; Theorem 5.6 and its
  proof, printed p. 153; Proposition 4.6, printed p. 150.
  [DOI](https://doi.org/10.1215/S0012-7094-95-07807-7)
- A. V. Zelevinsky, *Induced representations of reductive p-adic groups II.
  On irreducible representations of GL(n)*, Ann. Sci. ENS (4) 13 (1980),
  165–210. `zelevinsky-1980-induced-ii`, SHA-256
  `663c79f2ee236626385d242d83107410c1a3291ba5584d4b8abee9cf8af428ac`.
  §9.1 and Theorem 9.7, printed pp. 197–199.
- G. Henniart and B. Lemaire, *Formules de caractères pour l'induction
  automorphe*, J. reine angew. Math. 645 (2010), 41–84.
  `henniart-lemaire-2010-formules-caracteres-induction-automorphe`,
  SHA-256 `3606008fe60d58b356d08fec0d16a412bcc3c2cda25bc50510ddf5321ee5251e`.
  2.9, printed pp. 52–53 (the use of HH 5.6); 3.7, printed pp. 58–59.
  [DOI](https://doi.org/10.1515/CRELLE.2010.059)
