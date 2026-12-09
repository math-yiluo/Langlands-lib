# Trace class and the global character of an irreducible admissible representation

`IrreducibleTraceClassStatement` takes an irreducible admissible Hilbert
representation `π` of a linear real reductive group `R` of inner type. The
multiplicity of a continuous irreducible matrix type `τ` of `K` is the
dimension of its space of `K`-intertwiners into `π`. This dimension is at
most the dimension of `τ`.

The conclusion includes `HasGlobalCharacter` for each Haar measure on `G`.
It also asserts the existence of the trace of each slice operator for a
test `f : TestFunction R χ`, integrated over `⁰G`, when `A_G` acts in `π`
by `χ⁻¹`. Ordinary tests use compact support in `G` and the global character
is their trace distribution.

Knapp, *Representation Theory of Semisimple Groups*, Proposition 8.4,
printed p. 207, §VIII.9, printed p. 238, and the remark after Theorem 10.2,
printed p. 334 (1986), obtains the bound from the principal series. In the
compact picture Frobenius reciprocity counts the copies of the inducing type
in the restriction of `τ` to the compact minimal `M`. The same bound holds
on a Harish-Chandra subquotient since compact multiplicities are additive
in short exact sequences. Vogan, *Representations of Real Reductive Lie
Groups*, Lemma 4.1.5, printed p. 139 (1981), gives the multiplicity bound in
a principal series. The trace and character conclusions use the linear
multiplicity criterion of S2.5.
