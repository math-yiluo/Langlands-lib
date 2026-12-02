# Euler matching with a Hecke character under isobaric weak base change

The theorem `Langlands.Global.CuspidalPairFunctionalEquation.isobaricWeakBaseChangeHeckePairMatching`
proves `IsobaricWeakBaseChangeHeckePairMatchingStatement`. It matches the ordinary and
contragredient finite factors at the same cofinite set of spherical places, for the pair
setups and the finite type of upper constituents in the statement.
[Statement](IsobaricWeakBaseChangeHeckePairMatchingStatement.md)

## Spectra of the pair setups

The weak base change relation is given through spectral systems attached to the two isobaric
data. For the lower singleton, `IsobaricData.HasSpectralSystem.exists_ofCuspidal` provides an
attachment to its cuspidal class. `IsoClass.HasSpectralSystem.eigenvalues_eq` compares this
attachment with the lower setup's first presentation wherever both spectra are defined.

Upstairs, the first presentations of the setups form a `SpectralSystem.finiteSum` over the
given index type \(I\). Reindexing by `Fintype.equivFin I` gives the enumeration required by
`IsobaricData.HasSpectralSystem`. The enumeration preserves the multiset of classes and
the product of Euler polynomials, with each constituent occurring once for each of its
indices. The rank casts preserve the Euler polynomials. Isobaric spectral uniqueness and
`IsArithmeticWeakBaseChangeOf.of_sameEulerPolynomials` now transfer the weak base change
relation to the actual presentations, even when their universes differ from those of
the witnesses. Thus at each upper place \(w\) above a cofinite set of lower places \(v\), the
sum of the upper Satake multisets is the multiset of \(f_w\)-th powers of the lower spectrum,
where \(f_w\) is the residue degree.

For the second member of each pair, the equality of cuspidal classes identifies its spectrum
with that of `RankOneHecke.presentation`. The canonical rank-one Euler polynomial
\(1-\beta X\) identifies the singleton Satake spectrum \(\{\beta\}\), where \(\beta\) is the
character's uniformizer value. The contragredient spectrum lemma gives the inverse Satake
parameters for both members of the dual pair. Evaluating the spherical pair Euler
polynomial with a singleton second spectrum multiplies the argument by \(\beta\).
The unramified twist formula shifts the spectral parameter, which multiplies this argument
by the twist's uniformizer value, and by its inverse for the dual factor.

## The finite products

Take \(v\) where all relevant presentations are spherical, the spectrum comparison holds,
and \(\mu\) is unramified. These are cofinite conditions, including all upper places above
\(v\) and all indices in \(I\). By `HeckeCharacter.cyclicNormKernelUnramifiedOrder`, one may
also require that the extension is unramified above \(v\), that \(\kappa\) is unramified at
\(v\), and that \(\zeta=\kappa_v(\varpi_v)\) has order \(f=f_w\) for every \(w\mid v\).
Writing \(g\) for the number of such \(w\), the sum of ramification indices times residue
degrees gives \([E:F]=gf\).

For \(x\in\mathbb C\), evaluating Mathlib's factorization of \(X^f-x^f\) at \(1\) gives
\(\prod_{j<f}(1-\zeta^j x)=1-x^f\). The equivalence
`finProdFinEquiv` writes the \(gf\) indices as \(j+fk\) with \(j<f\) and \(k<g\).
Since \(\zeta^f=1\), the product over all twists repeats this identity \(g\) times.
The proof interchanges the product over twists with the multiset product over Satake
parameters and applies the identity to each parameter times \(\beta q_v^{-z}\).
At each upper place, the norm formula gives the uniformizer value \(\beta^f\) for
\(\mu\circ N_{E/F}\), and the residue cardinality is \(q_v^f\).
The comparison of the actual spectra therefore identifies the resulting denominator
product with the upper product. Taking reciprocals gives the equality of the ordinary
factors, with `numberFieldProductFactors_finite` grouping the upper factors by place
and constituent.

For the contragredient factors, the proof uses the same identity with
\(\zeta^{-1}\), \(\beta^{-1}\), and the inverse Satake multisets. The inverse of a
primitive root has the same order, and inversion commutes with the \(f\)-th power map and
with forming the sum of the upper multisets. Both product equalities are pointwise in \(z\)
with the complex inverse used in the definition of the finite factors.

## Provenance

The proof uses the root-of-unity product in Arthur and Clozel, *Simple Algebras, Base
Change, and the Advanced Theory of the Trace Formula*, Annals of Mathematics Studies 120
(1989), Chapter III, proof of Theorem 3.1, printed p. 201. The powering of the Satake
parameters is the weak base change condition of Chapter III, Definition 1.1, printed p. 199.
