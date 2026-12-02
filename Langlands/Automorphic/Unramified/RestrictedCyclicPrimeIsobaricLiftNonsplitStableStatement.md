# Cyclic base change of a cusp supercuspidal at a conjugate pair, in the non-split twist-stable case

`Langlands.Automorphic.Unramified.RestrictedCyclicPrimeIsobaricLiftNonsplitStableStatement`
is a proposition definition. It has the hypotheses and the conclusion of
`RestrictedCyclicPrimeIsobaricLiftStatement`, the restricted form of Arthur–Clozel,
Theorem III.4.2(a). It adds one hypothesis: the class is in the non-split
twist-stable case at the conjugate pair (`IsNonsplitTwistStablePair`, module
`Langlands.Automorphic.Unramified.NonsplitTwistStablePair`). The module states the
proposition and does not prove it. This page explains why the comparison of
simple trace formulas outlined for the complementary
`RestrictedCyclicPrimeIsobaricLiftSplitOrUnstableStatement` does not reach this
case.

Its universe parameters, in order, are `uF, uE, uV, uW`, as in
`RestrictedCyclicPrimeIsobaricLiftStatement`.

## The statement

The binders and hypotheses are those of
`RestrictedCyclicPrimeIsobaricLiftSplitOrUnstableStatement` (see its page), with
hypothesis 5 replaced by `S.IsNonsplitTwistStablePair E η v`. Write `c(v)` for
`Harris.conjPlace F v`. The hypothesis says four things:

- `v` has a single place `w` of `E` above it;
- `S` has at `v` a supercuspidal component `S_v` with `S_v ≅ S_v ⊗ (η_v ∘ det)`;
- `c(v)` has a single place `w'` of `E` above it;
- the same holds for the component `S_{c(v)}`.

The other hypotheses are the same: `F ⊆ E` CM fields with `E/F` Galois of prime
degree `ℓ`, `η` with norm kernel `E`, `v ≠ c(v)`, `S` with unitary central
character, supercuspidal at `v` and at `c(v)`, not isomorphic to its twist by
`η ∘ det`, and a weak automorphic induction of a unitary Hecke character `ξ` of a
number field `D` over `F`. The conclusion is that some cuspidal class `d` over `E`
has `ofCuspidal d` unitary and a weak base change of `ofCuspidal S.isoClass`.

The two added hypotheses are a proposition and its negation. So this statement
and `RestrictedCyclicPrimeIsobaricLiftSplitOrUnstableStatement` together imply
`RestrictedCyclicPrimeIsobaricLiftStatement`, by case distinction on
`S.IsNonsplitTwistStablePair E η v`. This module does not contain that
implication.

Since `w` is the only place above `v`, `E_w/F_v` is cyclic of degree `ℓ`, and
`η_v` has order `ℓ` by local class field theory. The isomorphism
`S_v ≅ S_v ⊗ η_v` multiplies the central character of `S_v` by `η_v^n`, so `ℓ`
divides `n = r + 1` in this case.

## What the comparison of simple trace formulas does not reach

**The local lifts at the two places.** Let `σ` generate `Gal(E/F)`. The
characters of `F_v^×` trivial on the norm group of `E_w` are the powers of `η_v`,
a group of order `ℓ`. Since `S_v ≅ S_v ⊗ η_v`, the stabilizer of `S_v` in this
group is the whole group. By Henniart–Lemaire II.4.12 (printed p. 96; in the
Library, `CuspidalSigmaLiftStructureStatement`), every `σ`-lift `Π_v` of `S_v`
to `GL_n(E_w)` is then `Π₁ × Π₁^σ × ⋯ × Π₁^{σ^{ℓ-1}}`, for a supercuspidal
representation `Π₁` of `GL_{n/ℓ}(E_w)` with `Π₁ ≅ Π₁^{σ^i}` only when `ℓ`
divides `i`. As `ℓ ≥ 2`, `Π_v` is induced from a proper parabolic subgroup. The
same holds at `c(v)`, for the lifts to `GL_n(E_{w'})`. Arthur and Clozel
describe the same shape in Proposition I.6.6(i) and Lemma I.6.10 (printed
pp. 58 and 62); their proof of Proposition I.6.6 uses Lemma III.6.6.

**A function with vanishing constant terms acts by zero there.** Let `φ` be a
compactly supported function on `GL_n` of a local field with vanishing constant
terms: `∫_N φ(x n y) dn = 0` for every proper parabolic subgroup `P = MN` and all
`x`, `y` (the Library's `HasVanishingConstantTerms`, module
`Langlands.BaseChange.CuspForm`, for the standard block parabolics). On a
representation induced from `P`, the operator of `φ` is an integral of these
constant-term integrals against the inducing representation, so it is zero. It
is then zero on every subquotient as well. So `tr(Π_v(φ_w) ∘ A) = 0` for every
cusp form `φ_w` on `GL_n(E_w)` and every isomorphism `A` of `Π_v` onto its
`σ`-conjugate. The lift identity `tr(Π_v(φ_w) ∘ A) = c · tr S_v(f_v)`, with
`c ≠ 0`, holds for every `f_v` concordant with `φ_w` (Henniart–Lemaire II.2.7,
printed p. 67). Hence `tr S_v(f_v) = 0` for every `f_v` concordant with a cusp
form on `GL_n(E_w)`, although `S_v` itself is supercuspidal. This is a local
fact: no concordant pair of cusp forms at `v` sees `S_v`. The same holds at
`c(v)`.

**The global lift.** By Theorem III.4.2(a), `S` has a cuspidal lift `Π`. Its
component `Π_w` is a `σ`-lift of `S_v` when `Π` is compatible with local base
change at `w`. Arthur and Clozel prove this compatibility at every place for
their lift, from the comparison of the discrete parts (strong lifting, Theorem
III.5.1, printed p. 212). For such a strongly compatible lift, `Π` is globally
cuspidal, while its components at `w` and `w'` are properly induced. At almost
all other places, where `S` and `E/F` are unramified, its component is an
unramified subquotient of an induced representation. So in a simple twisted
trace formula whose cusp form sits at `w`, at `w'`, or at one of these
unramified places, `Π` has twisted trace zero. The hypotheses give no place at
which `Π` is supercuspidal.

**The scope of the obstruction.** The obstruction concerns the comparison of
the companion page: concordant cusp forms at one place and functions with
elliptic support at another, for a strongly compatible lift. It does not show
that no other simple form of the trace formulas reaches this case. Arthur and
Clozel prove Theorem III.4.2(a) by comparing the discrete parts `I_disc,t` of
the twisted trace formula and of the trace formula. Their identity is
(17.7)–(17.8) at the end of Chapter II (printed p. 198). It is used as
(4.1) = (4.2) in the proof of Theorem III.4.2 (printed pp. 203–210). There the
test functions need not have vanishing constant terms. Besides the cuspidal
terms, the twisted side (4.2) contains terms
`|det(s − 1)|^{-1} tr(M(s, 0) σ ρ_{Q,π,E}(0, φ))` for representations induced
from proper Levi subgroups. On printed p. 207, in the proof of part (e), Arthur
and Clozel show that such a term does not vanish for suitable `φ` for a globally
induced representation `Π₁ × Π₁^σ × ⋯ × Π₁^{σ^{ℓ-1}}`, with `Π₁` cuspidal and
`Π₁ ≇ Π₁^σ`. That representation is the lift of a cuspidal `π` with
`π ≅ π ⊗ η`. Under hypothesis 4, the lift `Π` of `S` contributes on the
cuspidal spectrum, and strong compatibility implies proper induction at `w`
and `w'`. The vanishing constant terms at either of these places annihilate
the corresponding local action, so this simple comparison cannot detect `S`
with that choice of test.

## Which step of the complementary proof uses each alternative

The page of `RestrictedCyclicPrimeIsobaricLiftSplitOrUnstableStatement` outlines
the proof of the complementary case in six steps, numbered 0 to 5. Its
hypothesis `¬ S.IsNonsplitTwistStablePair E η v` has three alternatives: `v`
splits in `E`, or `S_v ≇ S_v ⊗ η_v`, or one of the same two at `c(v)`. Each is
used in step 1 only, the choice of a place `u` carrying concordant cusp forms
that see `S`:

- **`v` splits in `E`.** Then `u = v`. The group over `E` at `v` is
  `GL_n(F_v)^ℓ`, with `σ` permuting the factors. A pseudo-coefficient `f_v` of
  `S_v` (`exists_cuspForm_pseudoCoefficient`) and the tensor `(f_v, e, …, e)` are
  concordant. The tensor has vanishing constant terms along the localizations
  at `v` of the rational parabolic subgroups, and `tr S_v(f_v) = 1`.
- **`S_v ≇ S_v ⊗ η_v`, with `v` not split.** Then `u = v`. The stabilizer of
  `S_v` among the twists by powers of `η_v` is trivial, so by Henniart–Lemaire
  II.4.12 the `σ`-lift of `S_v` is supercuspidal. Concordant cusp forms with
  nonzero twisted trace on it (`TwistedSupercuspidalCuspFormMatchingStatement`)
  give `tr S_v(f_v) ≠ 0` by the lift identity.
- **The same at `c(v)`.** Then `u = c(v)`. The two places of the pair exchange
  roles: the cusp forms are placed at `c(v)`, and the functions with regular
  elliptic support at `v`.

Step 2, the functions with regular elliptic support at the other place `u'`,
uses only that `S` is supercuspidal at `u'`. It works whether or not `u'` splits
and whether or not `S_{u'}` is isomorphic to its twist by `η_{u'}`: the
character of `S_{u'}` does not vanish at every regular elliptic norm. The
other steps use none of the alternatives. In the present case the alternatives
fail at both places, so step 1 has no place `u`.

## Sources

J. Arthur and L. Clozel, *Simple Algebras, Base Change, and the Advanced
Theory of the Trace Formula*, Annals of Mathematics Studies 120 (1989),
registered as `arthur-clozel-1989-base-change` (SHA-256
`c2e47ee562810367ebcacd3f1c242eda40b9e78b271668e36d99ce31001f9a19`). Printed page
numbers are those of the book; the PDF page is the printed page plus 14.

- Theorem III.4.2(a), printed p. 202, and its proof, pp. 203–206. The proof of
  the whole theorem occupies pp. 203–210.
- The identities (17.7) and (17.8) of the discrete parts, printed p. 198,
  restated as (4.1) and (4.2) on printed p. 203.
- The term `tr(M(s, 0) σ ρ_{Q,π,E}(0, φ))` of a globally induced representation,
  printed p. 207, in the proof of Theorem III.4.2(e).
- Theorem III.5.1 (strong lifting), printed p. 212.
- Proposition I.6.6(i), printed p. 58, whose proof uses Lemma III.6.6; Lemma
  I.6.10 with the paragraph before it, printed p. 62.

G. Henniart and B. Lemaire, *Changement de base et induction automorphe pour
`GL_n` en caractéristique non nulle*, Mém. SMF 124 (2011), registered as
`provided-a0a5445aba86b871bcd83f08813de3234fddb463ff9bb3c9dfd60d2d2fcdae61`
(SHA-256 `7af2940c75a75937c1bf9096eb329931d4245cf592e3572db0ff93ec6e76c5e0`;
PDF page = printed page + 8): II.2.7, printed p. 67 (σ-lifts); II.4.12, printed
p. 96 (the σ-lift of a cuspidal representation).

M. Harris, *The local Langlands conjecture for `GL(n)` over a `p`-adic field,
`n < p`*, Invent. Math. 134 (1998), registered as `harris-1998-local-langlands`:
Proposition 4.8, printed p. 201, and its proof, pp. 201–203. That proof invokes
Lemma III.6.4 of Arthur–Clozel for the base change along a prime cyclic step and
the argument of Harris's Lemma 1.6. In the Library, Theorem III.4.2(a) is the
second premise of the monomial-transfer reduction
`Langlands.Global.HenniartMonomialCyclicTransferExactStabilizerReductionStatement`,
and `RestrictedCyclicPrimeIsobaricLiftStatement` is its restriction to the classes
to which that reduction applies it.

The statement is derived. It is the existence clause of Theorem III.4.2(a), in
the Library's vocabulary of weak base change, for the classes that satisfy the
hypotheses above. Arthur and Clozel state no such restricted form.
