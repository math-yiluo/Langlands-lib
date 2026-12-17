# Finite factors in the product comparison

Atobe, Gan, Ichino, Kaletha, Mínguez and Shin (AGIKMS,
arXiv:2410.13504v3, Appendix E.3, pp. 197–199) cancel local factors on
pure tests. `Langlands.Endoscopy.Real.FiniteLocalCancellationStatement`
extracts two elementary targets for the finite places. Their inputs
separate the local identities from the choice of tests on which one
may cancel. They make no assertions about the global product identity
or the forms at the distinguished and auxiliary real places.

## Retained places

In `RetainedFinitePlacesStatement`, take `F : LocalFormFamily A S` for
either field in the argument. The indices `A` and `S` can vary with
the field. At $s\in S$ write $P=F.\mathrm{finite}(s)$, $T=P.\mathrm{twisted}$
and $D=P.\mathrm{stable}$. These are linear forms on the **same** space
of available matching tests, for instance via `LocalFormPair.ofTransfer`.
Use the pinned Whittaker datum, Artin normalization and compatible
measures in making this identification.

* Where `useUnit s` holds, `P.UnitLine` gives a common test $e$ with
  $T(e)=1$ and $D(e)=1$, and every available test is $ce$. Linearity
  gives $T(ce)=c=D(ce)$, and $e$ witnesses `P.HasNonzeroTest`.
  The global identity must be available on the corresponding restricted
  tuples. No assertion on a larger test space follows from this argument.
* At every remaining place supply the extra local identity $T=D$ and
  `P.HasTwistedTest`, i.e. some available $x$ with $T(x)\ne0$.
  Then $D(x)=T(x)\ne0$ witnesses `P.HasNonzeroTest`. This is where an
  independent descent or a small-rank local comparison can be used.
  Even at a spherical place, if one keeps a larger test space the
  identity on that space needs justification.

The two conclusions are exactly the `finite` and `finite_nonzero`
inputs to `LocalFormFamily.LocalIdentities`. The pointwise formulation
does not require finiteness. In `LocalFormFamily.ProductIdentity`, `S`
is finite, so one can choose the witnesses simultaneously and the
product of their stable values is nonzero. The checked `Bool` example
applies the retained target at two places, with `false` using a unit line
and `true` using an independent comparison and a nonzero twisted value.

## Omitted places

For `OmittedUnitProductsStatement`, `O` indexes the other finite places.
Choose one matched unit $e_o$ at each. Supply **separately**

$$
\forall o,\ T_o(e_o)=1,\qquad \forall o,\ D_o(e_o)=1.
$$

The target says that both products over every finite subset of `O` are
one. This follows by taking finite products of the individual equalities.
It covers an infinite omitted set without introducing an infinite product
of distributions. No identity on all tests at $o$ is needed. Normalized
Hecke units, the Whittaker operator on a detected fixed line, and fixed
dimensions for the stable packet sums give local criteria for these values
as in `FiniteSphericalTraceStatement`. In particular the calculation for
two norm-one tori works without inferring nondiscreteness from sphericity.

## The unitary specialization

Compare C. P. Mok, *Endoscopic classification of representations of
quasi-split unitary groups* (arXiv:1206.0882v5), §7.1, pp. 189–190,
Proposition 7.3.1(ii) and §7.7, pp. 213–215, especially (7.7.3)–(7.7.5).
The checked specialization uses a sufficient case for a matched unit
calculation. For the **actual** generic GL image `p : GlobalGL.FormalSum`,
including the embedding characters, give all the components above $s$,
one at an inert place and both at a split place. Supply the Weil groups,
inertia subgroups and local correspondences. `UnramifiedFiniteImage`
requires `Generic p` and, for each block of `GlobalGL.localize f p`, a
representative trivial on inertia and on the Deligne $\mathrm{SL}_2$.
In the split case these localizations are the two entries of
`GlobalGL.localizeSplit`. Verifying the input for each block also avoids
confusing a simple endoscopic datum with a simple parameter.

The specialization takes the following additional inputs.

* `ramified` identifies places ramified in the CM extension.
  `atRamified` supplies the extra comparison **and** twisted witness at
  every such retained place.
* At other places `eligible` records the remaining local conditions for
  using a unit line. In application check the endoscopic data, spherical
  representations, pinning and measure choices, hyperspecial transfer and
  restriction of the available tests. `units` requires the unit line under
  these conditions and the component checks above. It makes no deduction
  of sphericity from unramifiedness of the field.
* `extra` supplies both comparison and twisted witness at each unramified
  place outside this case. The Lean example separates the two kinds of
  exceptions by cases on `ramified s`, then applies the retained target.

Retain all places where the omitted unit argument is unavailable. In
particular, a lower bound on a field degree (compare Mok, Lemma 7.2.1,
p. 192) does not prescribe two exact consecutive degrees. There is a
parity obstruction to assuming everywhere finite unramifiedness for a CM
extension over a totally real field of odd degree $d$. Indeed, given its
quadratic idele class character with sign at every real place, the product
of local values on the principal idele $-1$ must be one. The real product
is $(-1)^d$, while an unramified finite character is trivial on the unit
$-1$. Thus for odd $d$ some finite local character must be ramified.
This observation motivates `atRamified`. The specialization assumes the
local inputs and makes no field-existence assertion.

## A source of nonzero twisted tests

The last Lean example treats $\mathrm{GL}_n(E)$ over a characteristic-zero
nonarchimedean local field with a continuous coefficient involution
(possibly the identity). It uses `glTwist`, an irreducible admissible
representation, and a supplied `WhittakerTwist` as in AGIKMS §1.4,
p. 18. It assumes a surjective linear map from the common test space
to the GL tests, an identification of the twisted form there with the
twisted distribution, and equality of the forms.

Continuity and the square of `glTwist` give arbitrarily small compact
open subgroups preserved by its inverse via
`BaseChange.exists_compact_openSubgroup_symm_mem`. Apply
`BaseChange.exists_twistedDistribution_test_values` to the singleton
family with prescribed value one. The operator is injective because
it is a linear equivalence. Lift the resulting test by surjectivity
and use the local equality at that lift. This proves both nonvanishing
claims in this specialization. On a restricted space, nonvanishing
on the ambient group alone gives no such lift.

All comparisons, normalization and matching inputs must be obtained
independently of the degree $N$ real transfer assertion, its scalar being
one, Arthur Lemma 6.6.3, Mok Proposition 7.7.1 and any results depending
on them, including through stabilization or packet formulas. The finite
reduction itself uses no degree induction. An application invoking
smaller-degree descent must justify the strict decrease separately.
