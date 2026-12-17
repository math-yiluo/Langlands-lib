# Jet images of root valuation strata

`stratumJets` proves [`StratumJetsStatement`](StratumJets.md). The proof
uses [`cartanCoordinates`](CartanCoordinatesProof.md),
[`stratumIndex_spec`](StratumIndexProof.md) and
[`rootStratumImage`](RootStratumProof.md) to apply
[`cartanJets`](../../Algebra/RootValuation/CartanJetsProof.md) and
[`cylinderImage`](../../AlgebraicGeometry/CylinderImageProof.md).

## The image in a fixed presentation

Write $\ell=\operatorname{ord}(w)$ and $e=\texttt{stratumIndex}\ k\ P\ w\ m$.
A witness to the nonemptiness of `rootStratum` includes a point of the
Cartan stratum. The index bound $m_i\leq\ell e$ and the hypothesis $2e<N$
give
\[
  m_i<\ell(N-e)\leq\ell N.
\]
Fix any integral basis, twisted basis $E$ and compatible polynomial map
$g$. Applying the Cartan jet description at $N-e$ gives admissibility of
the source arcs at that level. At $N$ it gives a locally closed irreducible
locus realizing the same arcs, with codimension
$\operatorname{linearCost}(\alpha,W,\zeta,m,\ell N)$.

The image of the source arcs under $g$ is the intrinsic root stratum, and
each exact fibre there is finite. The index calculation gives Jacobian
order $e$ on the source. The cylinder image theorem now gives level-$N$
admissibility of the root stratum and a constructible irreducible jet
image. The image tests arc membership by truncation, and its codimension
is the source codimension plus $e$.

## Independence of the presentation

All presentations give the same test on arcs. The lemma `jet_subset`
converts inclusion on these tests into inclusion on scheme points.
Indeed, a nonempty constructible difference contains a closed point by
`GroupScheme.CentralizerProduct.constructible_nonempty_inter_closedPoints`,
since the jet space is Jacobson. By the Nullstellensatz the point is the
kernel of evaluation at a tuple over $k$. Extending that tuple by zero
gives an arc whose truncation recovers the tuple by `truncate_lift`.
Such an arc would distinguish the tests.

Consequently each image contains every other image and equals their union
`jetStratum`. To apply the properties of a single image to this union, take
an integral basis of the character lattice. The dual basis after scalar
extension gives the required dimension of the Lie algebra. Its Weyl action
satisfies $W^\ell=1$, so `TwistedBasis.nonempty` gives a twisted basis.
The Cartan coordinate formula gives invariance of the generator polynomials,
and `twistedPolynomial` supplies the compatible $g$.
