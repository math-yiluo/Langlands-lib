# Two spectral expansions before Hecke separation

`KPHeckeExpansion` is a sufficient condition for `KPHeckeMoment` at one
fixed norm and for one choice of ramified and infinite tests. The model is
P. Mezo, *Comparisons of general linear groups and their metaplectic coverings II*,
equation (45) and §13, printed pp. 572–575. The grouping by isobaric data
and the treatment of zero coefficients here are a derived formulation.

## Indices and support

Fix a positive rank cuspidal class `C` and a finite set `V` of finite places.
Write `D₀` for the one-element multiset containing `C`. The two sides have
coefficients `b` and `l`.

* On the covering side `X` indexes discrete terms and `J` indexes proper
  Levi terms. A predicate `P` on `X` selects the desired discrete terms.
  This allows distinct copies of equivalent representations. The intended
  predicate includes genuineness and local lifting to `C` everywhere outside `V`.
* On the linear side `l D` groups terms with the same isobaric datum `D`,
  a multiset of cuspidal classes. Equal local characters within any such
  group and convergence of any regrouping used to obtain this expansion
  must be justified in applications.

For each finite place outside `V` take an algebra over the complex numbers
and a character for each index on either side. Evaluation at an element is
bounded uniformly in the indices, and one element realizes the conjugates
of all the values. The expansion requires that multiplying the coefficients
by any finite product of these local eigenvalues gives two unconditional
sums with the same value.

The input `a` gives the **negative** of `l D₀` at `none` and the corresponding
`b` at each selected discrete index. Every selected index has the local
characters of `D₀` outside `V`. Conversely, any discrete index with nonzero
coefficient and all these characters must be selected.

Fix a spectral system `s` for `C`. For every nonzero linear term require
`KPHeckeEulerCompatibility` with its datum `D`. For every nonzero proper
Levi term require this compatibility with some datum of cardinality different
from one. Compatibility supplies a spectral system for `D` and says that,
off a finite set and where both Euler polynomials are defined, equality of
the local character with that of `D₀` implies equality of the two Euler
polynomials. These conditions model the use of unramified transfer and
lower-rank cuspidal support in the exclusion of proper Levi contributions.

## Proof of `KPHeckeExpansion.toMoment`

Inject the prescribed indices into the union of the two sides by sending
`none` to `D₀` and the remaining indices to their underlying discrete
indices. Supplement the image with every nonzero term outside it. Such a
discrete term differs from `D₀` at some place by the converse hypothesis.
A proper Levi term has support different from `D₀` by cardinality. A
remaining linear term has datum different from `D₀` by construction.
Thus all the auxiliary terms satisfy one of the alternatives of
`KPHeckeMoment`. Negate the linear sum and add it to the covering sum.
Reindex the resulting zero sum using `Function.Injective.hasSum_iff`.
Every omitted coefficient is zero, independently of the finite product
of eigenvalues. The proof retains the same algebras and character values.

This implication does not prove a global trace formula, the support
conditions, or the existence of the two expansions. In particular it uses
no trace formula assumption about covers of centralizers.
