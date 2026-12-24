# Whittaker dimension of the full residual packet

`ResidualWhittakerCountStatement` concerns a signed source with even
orthogonal residual group of strictly positive degree. Suppose that
`ConnectedLines` holds, so every irreducible admissible summand of a
residual restriction has at most one Whittaker functional up to scalar.
Then every full occurrence has a finite dimensional space of forms and
$$
\sum_{b\in\Pi_{\rm res}} \dim_{\mathbf C}
    \operatorname{Hom}_{N_0}(\pi_b,\xi)=2.
$$
The sum uses packet occurrences. It allows a contribution of two from a
single restriction with two generic summands.

## Origin and hypotheses

AGIKMS, *Local intertwining relations and co-tempered A-packets of
classical groups*, arXiv:2410.13504v3, Lemma 2.1.1 and Remark 2.1.2,
p. 34, distinguish the irreducible and reducible restrictions of a generic
orthogonal representation. This packet sum is a derived input for the
exterior action in Appendix D.2, pp. 181–182. The packet information is
important in passing from individual representations to the sum.

`SignedSource` includes multiplicity freeness of the full packet and, at
positive residual degree, `ResidualComponent` and `ResidualSelection`.
In the even case these give determinant twist on packet labels with its
component character identity, representatives preserving the datum in
each coset, splittings of the restrictions, and a selection meeting every
restriction with a unique generic member. Genericity propagates through
each restriction. Thus all generic restrictions share a connected
constituent and form a fibre closed under determinant twist. The
index-two count of `LeviOrbitCountStatement` counts both conjugates with
multiplicity. Connected multiplicity one converts this count to the
sum of dimensions above. The assertion leaves the connected
multiplicity hypothesis and the construction of the signed source as
inputs. It excludes the split degree-zero endpoint.
