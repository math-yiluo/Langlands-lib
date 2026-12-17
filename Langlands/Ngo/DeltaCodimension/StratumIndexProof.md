# The index and root orders on a nonempty stratum

`Langlands.Ngo.DeltaCodimension.stratumIndex_spec` proves
[`StratumIndexStatement`](StratumJets.md). Write
$\ell=\operatorname{ord}(w)$ and $W$ for the action of $w$ on the split
Cartan. In the notation of Goresky–Kottwitz–MacPherson, *Codimensions of
root valuation strata*, §§8.1–8.2, Lemma 8.2.1, pp. 17–18, the valuations
are $r(\alpha_i)=m_i/\ell$, so $\delta_r=(\sum_i m_i)/\ell$.
Here $c_w$ is `conductor W`. The index
$e=(\delta_r+c_w)/2$ is implemented by natural number division in
`stratumIndex`.

## Exact division and the Jacobian

Fix a lattice basis $B$, a twisted basis $E$, a polynomial tuple $g$
satisfying `E.IsTwist`, and a source arc $x$. The theorem
[`cartanAction`](CartanActionProof.md) gives
an integral matrix of period dividing $\ell$ in the basis `cartanBasis k B`.
The coordinate formula in [`cartanCoordinates`](CartanCoordinatesProof.md)
identifies the square of the split Jacobian
determinant with the product of all root forms times a nonzero scalar.
Since `E.expand x` has root orders $m_i$ by the definition of `sourceArcs`,
[`twistedJacobian`](../../Algebra/RootValuation/TwistedJacobianProof.md) gives
\[
  2\ell\,\operatorname{ord}_t\det(dg)_x = \sum_i m_i + \ell c_w.
\]
The order on the left belongs to the extended natural numbers. As
$2\ell>0$ and the right side is finite, the order is finite. Cancelling
$2\ell$ in natural number division gives both the exact multiplication
identity and the equality of the order with $e$ for every such choice.

To obtain the multiplication identity unconditionally on a nonempty
stratum, the proof constructs one such choice. The definition of
`rootStratum` supplies a twisted Cartan arc $y$ of the required orders.
Take an integral basis of the character lattice. Its dual after scalar
extension gives the dimension of the Cartan. As $W^\ell=1$ and $\zeta$
is primitive, `twistedBasis` gives $E$. Then `TwistedBasis.range_expand`
writes $y$ as `E.expand x`. Weyl invariance of the coordinate polynomials
allows `twistedPolynomial` to produce $g$.

## Bounding the root orders

The reflection in $\alpha_i$ sends it to $-\alpha_i$ at a distinct
index $j$. On each coefficient of $y$ the two linear forms have opposite
values. If either first nonzero coefficient occurred earlier, the other
form would vanish there, a contradiction. Thus $m_j=m_i$. Summing over
$\{i,j\}$ and using nonnegativity gives
\[
  2m_i\leq\sum_r m_r\leq 2\ell e,
\]
which yields $m_i\leq\ell e$.
