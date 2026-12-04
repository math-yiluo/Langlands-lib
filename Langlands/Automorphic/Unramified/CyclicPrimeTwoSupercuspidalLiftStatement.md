# Cyclic weak base change of a cusp that is supercuspidal at two places

`Langlands.Automorphic.Unramified.CyclicPrimeTwoSupercuspidalLiftStatement` is a
proposition definition. It is the existence part of Arthur–Clozel's Theorem
III.4.2(a) for a cuspidal class that is supercuspidal at two finite places, at
one of which the place splits or the local component is not isomorphic to its
twist by `η`. The module states the proposition and does not prove it.

Its universe parameters, in order, are `uF, uE, uV, uW`, and they are
independent. `F` lives in `uF` and `E` in `uE`. `uV` and `uW` are the universes of
the spectral presentations over `F` and over `E`.

## The statement

**Fields.** `F : Type uF` and `E : Type uE` are number fields, and `E` is an
`F`-algebra. `E/F` is Galois and `Module.finrank F E` is prime, so `E/F` is
cyclic of prime degree `ℓ`. The instance `IsUnramifiedAtInfinitePlaces F E`
(Mathlib) says that no complex place of `E` lies over a real place of `F`. Since
`E/F` is Galois, every infinite place of `F` then splits completely in `E`. The
additive adele quotients of `F` and `E` are compact. The vocabulary of cuspidal
classes takes these as instance hypotheses, and the Library proves them for every
number field (`adeleQuotientCompact`).

**The character.** `η` is a Hecke character of `F` with `η.HasNormKernel E`: it
takes the value `1` exactly on the image of the idele-class norm from `E`. This is
the character of Arthur–Clozel, printed p. 202, "vanishing exactly on
`F^× N(𝔸_E^×)`".

**The class.** `S` is a cuspidal realization over `F` of index `r` (matrix rank
`n = r + 1`), and `a`, `b` are finite places of `F`. The hypotheses are:

1. `S` has unitary central character
   (`ClassFieldTheory.Global.RelativeWeilGroup.HasUnitaryCentralCharacter S`);
2. `a ≠ b`;
3. `S.isoClass` has a supercuspidal component at `a` and one at `b`
   (`IsoClass.HasSupercuspidalComponent`, presentations in `uV`);
4. `a` has two distinct places of `E` above it
   (`∃ w₁ w₂ : FinitePlacesAbove E a, w₁ ≠ w₂`), or `S` has no supercuspidal
   component at `a` isomorphic to its twist by `η_a ∘ det`
   (`¬ S.HasTwistStableSupercuspidalComponent η a`, module
   `Langlands.Automorphic.Unramified.NonsplitTwistStablePair`). Since `ℓ` is
   prime, the first alternative says that `a` splits completely in `E`. Then
   `η_a` is trivial.

Nothing is assumed at `b` beyond supercuspidality. `b` may split or not, and the
component there may be isomorphic to its twist by `η_b`.

**Conclusion.** There is a cuspidal realization `T` over `E` of index `r` with
unitary central character whose class is a weak base change of the class of `S`
(`IsoClass.IsWeakBaseChangeOf` at `uF, uE, uV, uW`). Let `s` and `t` be
the Satake systems of spectral presentations of the two classes, in `uV` and `uW`.
The relation says that at almost all finite places `v` of `F`, the Satake
parameters of `t` at a place `w` above `v` are the powers of those of `s` at `v` by
the residue degree of `w` over `v`. This is the weak base change lift of
Arthur–Clozel, Definition III.1.1, with relation (1.1) between Hecke eigenvalues.

## Relation to Theorem III.4.2(a)

Arthur and Clozel's Theorem III.4.2(a) (printed p. 202) concerns a cyclic
extension `E/F` of prime degree `ℓ` and a cuspidal representation `π` of `GL_n(𝔸_F)`
induced from cuspidal, that is unitary, with `π ≇ π ⊗ η`. It gives a unique
`σ`-stable representation `Π` of `GL_n(𝔸_E)` lifting `π`, and `Π` is cuspidal.
The present statement differs as follows.

- It keeps the existence of a cuspidal weak lift and adds that the lift has
  unitary central character. It does not assert uniqueness or `σ`-stability.
- It assumes that `S` is supercuspidal at two distinct finite places, the
  condition of hypothesis 4 at one of them, and that `E/F` is unramified at the
  infinite places.
- It does not assume the global condition `π ≇ π ⊗ η`. If the component of `S` at
  `a` is not isomorphic to its twist by `η_a`, the global condition holds. If `a`
  splits, the condition at `a` is about the place alone.

These are the hypotheses under which the simple forms of the twisted trace
formula over `E` and the trace formula over `F` suffice, instead of the identity
(4.1) = (4.2) of the discrete parts used by Arthur and Clozel (printed
pp. 203–204). The test functions carry cusp forms at `a` and are supported on
regular elliptic elements at `b`. At the infinite places, which split, they are
matched by ordered convolution.

## Special cases

`RestrictedCyclicPrimeIsobaricLiftSplitOrUnstableStatement` treats CM fields `F`
and `E` and the conjugate pair `v`, `c(v)` with `v ≠ c(v)`. It assumes
supercuspidality at both places of the pair and the negation of
`IsNonsplitTwistStablePair`. It also assumes that the class is not isomorphic to
its global twist by `η` and that it is a weak automorphic induction of a unitary
Hecke character. Its conclusion is the same, written for unitary singleton
isobaric data. It follows from the present statement at the same universes. A
totally complex `F` makes `E/F` unramified at the infinite places, and by
`not_isNonsplitTwistStablePair_iff` one of `v`, `c(v)` satisfies hypothesis 4 and
serves as `a`, with the other as `b`. The last two hypotheses are not needed.

## Source

J. Arthur and L. Clozel, *Simple Algebras, Base Change, and the Advanced
Theory of the Trace Formula*, Annals of Mathematics Studies 120 (1989),
registered as `arthur-clozel-1989-base-change` (SHA-256
`c2e47ee562810367ebcacd3f1c242eda40b9e78b271668e36d99ce31001f9a19`). Printed
page numbers are those of the book; the PDF page is the printed page plus 14.
Definition III.1.1 (weak lifting), printed p. 199. Definition III.4.1 and
Theorem III.4.2(a), printed p. 202. The identity (4.1) = (4.2) and the start of
the proof of (a), printed pp. 203–204.

The statement is derived. It is the existence clause of Theorem III.4.2(a), in
the Library's vocabulary of weak base change, for the classes that satisfy the
two-place hypotheses above. Arthur and Clozel state no such restricted form.

See also: [restricted lifting proposition](RestrictedCyclicPrimeIsobaricLiftSplitOrUnstableStatement.md),
[the non-split twist-stable pair](NonsplitTwistStablePair.md).
