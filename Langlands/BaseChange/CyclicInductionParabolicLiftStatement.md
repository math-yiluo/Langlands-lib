# `κ`-lifts and normalized parabolic induction

The module `Langlands.BaseChange.CyclicInductionParabolicLiftStatement`
states the compatibility of `κ`-lifts with normalized parabolic induction,
Henniart–Herb §4.6, Proposition, with the operator and the constant of the
induced lift given by Henniart–Lemaire (2010), 3.7, Proposition, in two
forms:

- `CyclicInductionInducedLiftStatement`: without irreducibility of the
  induced representations;
- `CyclicInductionParabolicLiftStatement`: the form of the sources, which
  assume the two induced representations irreducible. The module derives it
  from the first (`cyclicInductionParabolicLift_of_inducedLift`).

The module also defines the sign `inductionBlockSign F B d`.

## Setting

As in `CyclicInductionDiscreteSeriesLiftStatement`: `F` is a nonarchimedean
local field of characteristic zero, `E/F` a finite extension with its module
topology and an `F`-automorphism `σ₀` with `IsCyclicAlgebra σ₀ d`, `κ` a
continuous character `Fˣ →* Circle` with kernel the norm group
`LocalClassField.normSubgroup F E`, `b` an `F`-basis of `E` indexed by
`Fin d`, and `e₀ ≠ 0` in `E` with `σ₀ e₀ = (-1)^{m(d-1)} e₀`.

The rank `m` is positive, as in Henniart–Herb (§2.1 and §4.6 work with
positive ranks and positive block sizes); then the block shape has at least
one block. Let `B = (m₁, …, m_r)` be a block shape of `m`. For each block `a` the
statement takes `e_a ≠ 0` in `E` with `σ₀ e_a = (-1)^{m_a(d-1)} e_a`, the
condition under which `e_a` defines the transfer factor of `GL_{m_a}(E)` in
`GL_{m_a d}(F)`, and `h ∈ Fˣ` with `e₀ = h e₁ ⋯ e_r`. Such an `h` exists: the
quotient `e₀ (e₁ ⋯ e_r)⁻¹` is fixed by `σ₀`, since `Σ m_a = m`.

## The statement

Let `τ_a` be irreducible admissible representations of `GL_{m_a}(E)` and
`π_a` irreducible admissible representations of `GL_{m_a d}(F)`, with
operators `A_a` and constants `c_a` such that

```text
IsKappaLift b κ σ₀ e_a τ_a hτ_a π_a hπ_a A_a c_a      for every block a.
```

Write `τ = i(τ₁, …, τ_r)` for the normalized induction to `GL_m(E)` from the
standard upper parabolic subgroup of type `B`, and `π = i(π₁, …, π_r)` for the
normalized induction to `GL_{md}(F)` from the standard upper parabolic
subgroup of type `(m₁d, …, m_rd)` (`scaledBlockShape B d`), both by
`LocalFieldData.normalizedProductInduced`. `CyclicInductionInducedLiftStatement`
asserts, and `CyclicInductionParabolicLiftStatement` asserts under the
additional hypotheses that `τ` and `π` are irreducible,

```text
IsKappaLift b κ σ₀ e₀ τ hτ π hπ A (κ(h ε)⁻¹ · c₁ ⋯ c_r),
```

where the admissibility proofs are `isAdmissible_normalizedProductInduced`,
`A = inducedKappaIntertwiner` is the operator
`A(f)(g) = κ(det g) (A₁ ⊗ ⋯ ⊗ A_r)(f(g))` of
`Langlands/BaseChange/CyclicInductionInducedIntertwiner.lean`, and

```text
ε = inductionBlockSign F B d = (-1)^{(Σ_{a<b} m_a m_b) · d(d-1)/2}.
```

## Relation to the sources

Henniart–Herb, §4.6, Proposition (printed p. 150): if `τ = I(τ₁, …, τ_r)` is
irreducible, each `τ_i` has a `κ`-lift `π_i`, and `π = I(π₁, …, π_r)` is
irreducible, then `τ` has `π` as a `κ`-lift. Henniart–Lemaire (2010), 3.7,
Proposition (printed p. 58), make the operator and the constant precise:
with `A` associated to the `A_i` as in their 3.5 (printed p. 56),
`c(τ, π, A) = ζ ∏ c(τ_i, π_i, A_i)` with `ζ = κ(h e)⁻¹`, where their `e` is
the sign `ε` above (their 3.6, printed p. 57, which proves Henniart–Herb's
§4.6, Lemma 1 with this constant: the transfer factor of `GL_m(E)` at an
element of the Levi subgroup is `κ(h ε)` times the product of the transfer
factors of the blocks). Their definitions agree with those of
`IsKappaLift`: the operator goes from `κπ` to `π` (their 2.6, printed
p. 50), the matching of test functions is
`Δ(γ) |D_G(γ)|_F^{1/2} Λ^G_κ(φ, γ) = |D_H(γ)|_E^{1/2} Λ^H(f, γ)` (their
2.4, printed p. 47), which is `AreKappaMatching` since
`inductionTransferFactor` contains the factor
`|D_G(γ)|_F^{1/2} |D_H(γ)|_E^{-1/2}`, and the constant is defined by
`tr(π(φ) A) = c tr τ(f)` (their 2.6).

Henniart and Lemaire embed `GL_m(E)` in `GL_{md}(F)` by a basis of
`E^m = E^{m₁} ⊕ ⋯ ⊕ E^{m_r}` built from bases of the summands. The
embedding `restrictionEmbedding b m` is of this kind, built from the basis
`b` of `E` in every coordinate; on the Levi subgroup it is the product of
the embeddings `restrictionEmbedding b m_a`. Henniart and Lemaire induce
from the lower block parabolic subgroups; the statement uses the Library's
upper ones. The character formula for the induced representation that their
proof uses (their equation (*), Henniart–Herb §4.6, Lemma 2) involves the
Levi subgroup only, so the constant is the same.

Henniart and Lemaire treat a cyclic `F`-algebra `E`; the statement takes a
field, as `CyclicInductionDiscreteSeriesLiftStatement` does. Their chapter 3
assumes that `F` is a finite extension of `ℚ_p`, which is the case of a
nonarchimedean local field of characteristic zero.

## Irreducibility of the induced representations

Henniart–Herb state §4.6, Lemma 2 (the twisted character of an induced
representation) and the Proposition for irreducible induced representations,
and Henniart–Lemaire, 3.7, keep this hypothesis; it places `π` in the class of
irreducible `κ`-stable representations for which Henniart–Herb 3.7 define
lifts. `CyclicInductionInducedLiftStatement` asserts the conclusion without
it, keeping the irreducibility of the blocks. Its proof has to extend the
source argument to induced representations that may be reducible:

- the twisted formula for the character of the induced representation with
  the induced operator of Henniart–Lemaire 3.5. Its derivation ([Cl1,
  Theorem 2] and [Rg2, Proposition 7.4] as cited by Henniart–Herb) computes
  `tr(π(φ) ∘ A)` through the constant term of `φ` along the parabolic
  subgroup, which does not involve the irreducibility of `π`; the Library's
  σ-twisted analogue `TwistedVanDijkStatement` is stated for arbitrary
  admissible blocks;
- the ordinary formula for the character of `τ` (their (**)), which holds for
  every normalized induction of admissible representations
  (`InducedCharacterFormulaStatement` in the Library requires only irreducible
  blocks);
- the passage from the identity of character functions on the regular set to
  the identity of distributions for matching functions by the Weyl integration
  formula (Henniart–Lemaire 2.8, Remark (5)), which uses the local
  integrability of the characters of the admissible representations of finite
  length `τ` and `π`.

The character identities of the blocks (Henniart–Lemaire 2.8 (i)) are used
for irreducible blocks, as in the sources.

## The proof in the sources

Henniart–Herb prove the proposition by combining their Proposition 3.11 (a
`κ`-lift is characterized by an identity between the twisted character
function of `π` and the character function of `τ` on the elements of
`GL_m(E)` regular in `GL_{md}(F)`), §4.6, Lemmas 1 and 2 (the comparison of
transfer factors on the Levi subgroup, and the formula for the twisted
character of an induced representation, after van Dijk, Clozel and
Rogawski), and the ordinary formula for the character of an induced
representation. Henniart–Lemaire, 3.7, write out this argument. The module
does not prove `CyclicInductionInducedLiftStatement`; it proves only that it
implies `CyclicInductionParabolicLiftStatement`, by forgetting the two
irreducibility hypotheses.

## Sources

- G. Henniart and R. Herb, *Automorphic induction for GL(n) (over local
  non-archimedean fields)*, Duke Math. J. 78 (1995), 131–192.
  `henniart-herb-1995-induction`, SHA-256
  `5e753525048b08007d9605baa9019c8e792512887305ec2e39ae9c3bee6a963e`.
  §4.6, Lemmas 1 and 2 and Proposition, printed pp. 149–150; Proposition
  3.11, printed pp. 144–145; Definition 3.7, printed p. 141.
  [DOI](https://doi.org/10.1215/S0012-7094-95-07807-7)
- G. Henniart and B. Lemaire, *Formules de caractères pour l'induction
  automorphe*, J. reine angew. Math. 645 (2010), 41–84.
  `henniart-lemaire-2010-formules-caracteres-induction-automorphe`,
  SHA-256 `3606008fe60d58b356d08fec0d16a412bcc3c2cda25bc50510ddf5321ee5251e`.
  2.4 and 2.6, printed pp. 47–50; 3.4–3.7, printed pp. 56–59.
  [DOI](https://doi.org/10.1515/CRELLE.2010.059)
