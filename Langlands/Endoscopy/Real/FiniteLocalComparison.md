# Finite matching tests and Arthur's local reduction

`ArthurLocalComparisonStatement` is a conditional reduction for one auxiliary
finite place in the argument of AGIKMS, Appendix E.3, pp. 197–199. The global
sum, its localization `L`, and the two bounds are as in
[ArthurFinitePlace](ArthurFinitePlace.md). The goal is equality of two linear
forms on `P.Test`. For a product datum the stable form here means evaluation
of the product of the two stable distributions on the transfer, extended
linearly from pure tensors (Arthur, §2.2, pp. 64–65). Realizing the parameters,
forms and transfer is external to the reduction.

## Which forms enter

`PinnedTransfer.forms` gives a concrete way to supply `P`. Use the pinned
signed inverse transpose `glTwist` with the identity field automorphism over
`L.K`. The last Lean example checks the specialization of the conditional
statement to precisely this twist. As in AGIKMS §1.4, p. 18, the standard
module has a nonzero functional for the pinned Whittaker datum and the
intertwiner fixes the functional. `descends` is the equation on the supplied
surjective equivariant quotient map. This also allows a nongeneric quotient.
For a test $x$ the two values are

$$
 \operatorname{tr}\bigl(\pi_\mu(\mathrm{realize}(\mathrm{left}(x)))
                   \circ \mathrm{op}\bigr),\qquad
 \mathrm{stable}([\mathrm{right}(x)]).
$$

Here `BaseChange.twistedDistribution` takes the finite-rank trace. The square
brackets denote the stable orbital quotient. Each `SimultaneousTransfer.Matching`
row on the source equals the corresponding stable orbital value on the target.
One can take `X` to be a subspace of matching pairs. The construction requires
no surjectivity from `X` onto either test space.

For the application, take `realize` to present the source tests as functions
on the GL torsor in the pinned coordinate. Use compatible measures on the
groups and centralizers, `μ` on GL, and the corresponding Haar frames. Include
all index factors and the Whittaker-normalized Artin transfer factor $\Delta_A$
(AGIKMS §F.7, p. 212) in the matching coefficients. Identification of the
supplied orbital families, measures, pinning, standard module, quotient and
stable distribution with those for `L` and its embedding is additional
mathematics. The row and operator equations alone do not certify it. The
statement works directly with `LocalFormPair` so it also applies to any
other realization of these two forms.

## Infinite centralizer

`Descends` asks for deletion of a paired hyperbolic plane of `L.coords` in
this case. `RemovesPlane` identifies the remaining indices, characters,
part labels and duality pairing and requires $m+2=N$ and $m<N$. A degree-zero
remainder is allowed, with the trivial comparison to be supplied there.
The family `Q` specifies the lower forms. `LowerIdentities` asks for their
comparison only on such deletions. A common linear contraction $T$ of matching
tests, which may incorporate the common GL factor of the Levi, must give the
two descent formulas separately. Substituting the lower identity then gives
the desired equality on `P.Test`.

This is one sufficient form of the induction indicated on p. 358 of Arthur.
Both compatibility of descent with transfer and descent of the normalized
trace are inputs. The quasicharacters in the localization need not be bounded.
The bounded nondiscrete discussion in Arthur §6.6, pp. 353–355, would alone
leave a gap here. For non-tempered data the two formulas must still be
established, including any continuation or passage to a quotient they require.

## Finite centralizer and the small cases

Apply `ArthurFinitePlaceStatement` with `ArthurCharacterBoundStatement`.
For $1<N$ the remaining case has $N=r=2$ or $3$ inequivalent characters of
square one, each of degree one. They are bounded. The dual group is orthogonal
and the datum is simple, while the parameter is composite. These are the
small discrete parameters of Arthur, Lemma 6.6.2, pp. 356–357. Use the
embedding for the determinant of the sum. In degree two the two characters
are distinct, so the determinant is nontrivial and the group is the nonsplit
special orthogonal torus. In degree three the group is $\mathrm{Sp}(2)$
with dual $\mathrm{SO}(3,\mathbb C)$. Multiplying all three characters by
their product gives determinant one. An argument using this replacement
must also transport the normalized forms back to the original embedding.
`SmallCases` asks for the comparisons on the original tests.

The ambient local field in Arthur is of characteristic zero (p. 1) and
§6.6 maintains the nonarchimedean assumption (p. 353). `L` includes both.
In Lemma 2.5.5, p. 119, the characteristic restriction refers to the **residue**
field. `Dyadic` tests exactly that field. On p. 357 the degree-three
normalization uses an analogue of the lemma away from two and variation of
the global field at two. Accordingly `threeDyadic` is a separate hypothesis.
`two` covers both residue characteristics. The proof on p. 356 invokes the
global assertion of Lemma 5.4.2 for pullback and discusses the main assertion
(b) there only for degree three. Moreover the finite paragraph in the proof
of Lemma 6.6.3, p. 358, cites Lemma 6.4.1, whose subject is local intertwining
(pp. 332–334). Neither a pullback with unspecified normalization nor that
intertwining assertion gives the full equality needed here. Each small input
asks for equality at every available matching test, which suffices by linear
extensionality.

All these comparisons and normalizations must be obtained independently of
the degree-$N$ real identity and its product scalar. This excludes an indirect
appeal through stabilization, classification or multiplicity, as well as use
of Arthur Lemma 6.6.3 or Mok Proposition 7.7.1 as a premise. The result here
is a target for the reduction, with the example conditional on that target.
It supplies no global comparison or globalization.
