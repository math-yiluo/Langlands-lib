# Cyclic automorphic induction of generic unitary representations

`Langlands.BaseChange.CyclicInductionGenericUnitaryLiftStatement` states that
every irreducible generic unitary representation of `GL_m(E)` has a `κ`-lift
to `GL_{md}(F)` that is irreducible, admissible, unitarizable and generic. It
is the case of generic unitary representations of Henniart–Herb, Theorem 5.6,
as Henniart–Lemaire (2010), 2.9, record it.

## The statement

The setting is that of `CyclicInductionDiscreteSeriesLiftStatement`: `F` a
nonarchimedean local field of characteristic zero; `E/F` a finite extension
with its module topology and an `F`-automorphism `σ₀` with
`IsCyclicAlgebra σ₀ d`; `m > 0`; a continuous character `κ : Fˣ →* Circle`
whose kernel is the norm group `LocalClassField.normSubgroup F E`; an
`F`-basis `b` of `E` indexed by `Fin d`; and `e₀ ≠ 0` with
`σ₀ e₀ = (-1)^{m(d-1)} e₀`.

Let `τ` be an admissible representation of `GL_m(E)` on a complex vector
space in `Type uW`, unitarizable (`IsUnitarizable`), and generic for some
nontrivial continuous unitary additive character `ψ` of `E`: after the
reindexing along `r + 1 = m`, `Whittaker.IsGeneric ψ r` holds, which
includes irreducibility. The statement gives a complex vector space `V` in
`Type (max u uV)`, an admissible representation `π` of `GL_{md}(F)` on it, a
linear endomorphism `A` and a scalar `c`, such that `π` is irreducible,
unitarizable, generic for some nontrivial continuous unitary additive
character of `F`, and

```text
IsKappaLift b κ σ₀ e₀ τ hτ π hπ A c.
```

The conclusion has the shape of that of
`CyclicInductionDiscreteSeriesLiftStatement`. The space of `π` lies in
`Type (max u uV)`, the universe of the normalized parabolic inductions
(`LocalFieldData.normalizedProductInduced`) of representations in `Type uV`
of the Levi subgroups of `GL_{md}(F)`, `F : Type u`: the lift is constructed
as such an induction.

## Source and argument

Henniart–Lemaire (2010), 2.9 (printed pp. 52–53): by Tadić's classification
every irreducible generic unitary representation `τ` of `GL_m(E)` has
`Gal(E/F)`-regular segments, hence a `κ`-lift `π` that is generic, and unitary
by the recipe of Henniart–Herb, Theorem 5.6. In detail, as in the route note
`notes/harris/restricted-cyclic-inputs-route.md` (R2, K6, item 5):

1. `τ ≅ η₁ν^{s₁} × ⋯ × η_rν^{s_r}` with irreducible square-integrable `η_a`
   and `|s_a| < 1/2`, the family `(η_a, s_a)` stable under `(η, s) ↦ (η, -s)`
   (Tadić, Theorem D; Zelevinsky, Theorem 9.7; Henniart–Herb 2.3, Lemma).
2. The family `(η_aν^{s_a})` is Galois-regular (Henniart–Herb 2.4): the
   segment of `η_aν^{s_a}` has centre `s_a`, a Galois conjugate of a segment
   has the same centre, and two linked segments have centres that differ by
   at least `1`, while `|s_a - s_b| < 1`.
3. Each `η_a` has a `κ`-lift `π_a` (Henniart–Herb, Theorem 8.1 (A)(i)), which
   is tempered (5.3, Corollary 2); `π_aν^{s_a}` is a `κ`-lift of `η_aν^{s_a}`
   (4.5 (b)).
4. By Theorem 5.6, `π = π₁ν^{s₁} × ⋯ × π_rν^{s_r}` is irreducible, generic and
   a `κ`-lift of `τ`; it is unitarizable because the `π_a` are tempered and
   the family `(π_a, s_a)` is Hermitian symmetric with `|s_a| < 1/2`
   (Tadić, Theorem D (i)).

This module states the proposition and does not prove it.

## Sources

- G. Henniart and R. Herb, *Automorphic induction for GL(n) (over local
  non-archimedean fields)*, Duke Math. J. 78 (1995), 131–192.
  `henniart-herb-1995-induction`, SHA-256
  `5e753525048b08007d9605baa9019c8e792512887305ec2e39ae9c3bee6a963e`.
  2.3–2.4, printed p. 137; 4.5 (b), printed p. 149; 5.3, printed
  pp. 151–152; Theorem 5.6, printed p. 153; Theorem 8.1, printed p. 173.
  [DOI](https://doi.org/10.1215/S0012-7094-95-07807-7)
- G. Henniart and B. Lemaire, *Formules de caractères pour l'induction
  automorphe*, J. reine angew. Math. 645 (2010), 41–84.
  `henniart-lemaire-2010-formules-caracteres-induction-automorphe`,
  SHA-256 `3606008fe60d58b356d08fec0d16a412bcc3c2cda25bc50510ddf5321ee5251e`.
  2.9, printed pp. 52–53. [DOI](https://doi.org/10.1515/CRELLE.2010.059)
- M. Tadić, *Classification of unitary representations in irreducible
  representations of general linear group (non-archimedean case)*, Ann. Sci.
  ENS (4) 19 (1986), 335–382. `tadic-1986-unitary`, SHA-256
  `08e4e1e7c1ccc1e340999287867bc0448f3d8f4bab49906fbf1deda866ae4683`.
  Theorem D, printed pp. 338–339.
