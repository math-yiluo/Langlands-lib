# Langlands parameters of tempered Hilbert representations of `GL_n(ℝ)` and `GL_n(ℂ)`

Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered
A-packets of classical groups* (arXiv:2410.13504v3, source `agikms-2410-13504-v3-pdf`,
§2.5, p. 44), write an irreducible tempered representation of a Levi subgroup
$M = \mathrm{GL}_{n_1}(E) \times \cdots \times \mathrm{GL}_{n_m}(E) \times G_0$ as
$\pi = \tau_1 \boxtimes \cdots \boxtimes \tau_m \boxtimes \pi_0$ with irreducible
tempered factors. They denote the individual Langlands parameters by $\phi_{\tau_i}$
and $\phi_{\pi_0}$. Section 1.7, p. 25, uses the parameter of the tempered
representation of $M$ to normalize intertwining operators.

The tempered $\tau_i$ have bounded parameters under the general linear correspondence.
This module states this boundedness for the Hilbert representations of `GL_n(ℝ)` and
`GL_n(ℂ)` that occur as factors of tempered representations of archimedean Levi subgroups,
in terms of the Library's archimedean correspondence for general linear groups. It contains
definitions and one statement and proves nothing.

## From Hilbert representations to blocks

The Library's archimedean correspondence for `GL_n(F)`, `F = ℝ` or `ℂ`
(`Langlands.NormalizedIntertwining.Archimedean`), is phrased for a `Block F n`: a space of
smooth complex functions of moderate growth on `GL_n(F)` stable under right translation and
right derivatives, whose `K`-finite functions form a `(𝔤, K)`-module. Its Langlands
parameters are `IsRealLanglandsParameter b ds` for a list `ds : List RealBlock` of
one-dimensional and two-dimensional blocks of the Weil group `W_ℝ`, and
`IsComplexLanglandsParameter b ds` for a list `ds : List ComplexCharacterData` of characters of
`ℂ^×`: the blocks are in Langlands order and the standard module of `ds` maps nonzero to the
`(𝔤, K)`-module of `b`.

A Hilbert representation `τ : HilbertRepresentation (GeneralLinear n F)` reaches these
parameters through the Library's `IsInfinitesimallyEquivalent`
(`Langlands.Representation.Archimedean.StandardModule`): a linear isomorphism of the smooth `K`-finite vectors
of `τ` onto the `K`-finite functions of a function space which intertwines `τ(k)` with right
translation by `k ∈ K` and the derived action `dτ(X)` with the right derivative along `X`.
Here `K = O(n)` (`unitaryCompact ℝ n`) or `K = U(n)` (`unitaryCompact ℂ n`), and the charts
of `GL_n(F)` are those of `matrixModel F n`.

* `IsRealHilbertParameter τ ds`, for `τ` a Hilbert representation of `GL_n(ℝ)` and
  `ds : List RealBlock`: there is an irreducible admissible block `bl : Block ℝ n`
  (`Block.IsIrreducibleAdmissible`) such that `τ` is infinitesimally equivalent to
  `bl.space` and `IsRealLanglandsParameter bl ds`.
* `IsComplexHilbertParameter τ ds`, for `τ` a Hilbert representation of `GL_n(ℂ)` and
  `ds : List ComplexCharacterData`: the same with `Block ℂ n` and
  `IsComplexLanglandsParameter`.

## Bounded parameters

A block of `W_ℝ` (`RealBlock`) is a character of `ℝ^×` or the induction of a character of
`ℂ^×`, with exponent `realBlockExponent x`, the real part of its complex exponent. A
character of `ℂ^×` (`ComplexCharacterData`) is `z ↦ (z/|z|)^l |z|^{2t}` with exponent `t`.
The image of the corresponding Weil group representation is bounded exactly when all these
real parts vanish.

* `IsBoundedReal ds`: `realBlockExponent x = 0` for every `x ∈ ds`.
* `IsBoundedComplex ds`: `d.exponent.re = 0` for every `d ∈ ds`.

For the Library's parameter systems `realParameterSystem` and `complexParameterSystem` these
are the conditions on the exponents in `IsTemperedBlock`: a block with a parameter satisfying
`IsBoundedReal` or `IsBoundedComplex` is a tempered block in the sense of
`Langlands.NormalizedIntertwining.Archimedean.IsTemperedBlock`. For irreducible admissible
blocks the Library proves that a complex Langlands parameter is unique up to order
(`complexLanglandsParameter_perm`), and that a real one is unique up to order once one
parameter is bounded (`realLanglandsParameter_perm_of_tempered`).

## The statement

`TemperedGLParameterStatement` is the conjunction of two assertions, one for `GL_n(ℝ)` and
one for `GL_n(ℂ)`, for every `n`. Let `τ` be a unitary irreducible Hilbert representation of
`GL_n(F)` and `μ` a Haar measure on the zero group of `glReal n` or `glComplex n` (by the
Library's `GeneralLinearStructure`, the subgroup `{g : |det g| = 1}`).
`Langlands.RealReductive.IsTempered` requires unitarity on the zero group and
`K`-finite matrix coefficients on that group in `L^p(μ)` for every `p > 2`.
The statement separately assumes unitarity on the whole group. Under these
hypotheses `τ` has a bounded Langlands parameter.

* over `ℝ`: `∃ ds, IsRealHilbertParameter τ ds ∧ IsBoundedReal ds`;
* over `ℂ`: `∃ ds, IsComplexHilbertParameter τ ds ∧ IsBoundedComplex ds`.

The measurable structure and Borel property of the zero group are bound in the statement
together with the Haar measure.

### Mathematical source

The assertion combines two classical facts about `GL_n(F)`.

1. An irreducible unitary representation is realized on a space of functions as above: for a
   nonzero vector `w`, the matrix coefficients `g ↦ ⟨w, τ(g)v⟩` of the smooth vectors `v`
   are bounded smooth functions forming a block. The Library’s inner product is linear
   in its second slot, so the map `v ↦ ⟨w, τ(·)v⟩` is complex linear. It is injective
   when `τ` is irreducible. Its `(𝔤, K)`-module is irreducible and admissible by
   Harish-Chandra's theorems on unitary representations.
2. Badulescu and Renard, *Unitary dual of GL(n) at archimedean places and global
   Jacquet–Langlands correspondence* (Compositio Math. 146 (2010), source
   `badulescu-renard-2010-unitary-dual`), §3, printed p. 1124: by Theorem 3.1 every
   irreducible tempered representation of `GL_n(F)` is the irreducible product
   `δ_1 × ⋯ × δ_l` of square integrable modulo centre representations, and by Theorem 3.3
   (printed pp. 1124–1125) the Langlands classification identifies irreducible
   representations with multisets of essentially square integrable modulo centre
   representations. For `F = ℝ` these are characters of `GL_1(ℝ)` and discrete series of
   `GL_2(ℝ)`, for `F = ℂ` characters of `GL_1(ℂ)`. Square integrability modulo the centre
   with unitary central character makes the exponent of each of them purely imaginary,
   so the Weil-group blocks of a tempered representation have exponents of real part `0`.

The step from these facts to the Library's formulation, through the standard modules and
standard intertwiners of `IsRealLanglandsParameter` and `IsComplexLanglandsParameter`, is
part of what a proof of the statement has to supply.
