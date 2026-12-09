# Completeness of Schur functions on the compact torus

`Langlands.RealReductive.torusSchurCompleteness` proves
`Langlands.RealReductive.TorusSchurCompletenessStatement` for every finite index type
and every rank. An integrable Weyl-invariant density whose Schur pairings
vanish is zero almost everywhere for Lebesgue measure restricted to the period box.

## Weyl orbit sums

For positive rank \(n\), write \(z_{i,a}=\exp(\mathrm{i}\theta_{i,a})\),
\(\delta(a)=n-1-a\), and \(A_k=\prod_i\det(z_{i,c}^{k(i,r)})_{r,c}\).
The base alternant \(D\) is \(A_k\) with \(k(i,a)=\delta(a)\) in every factor.
The proof uses the cross-multiplied identity \(D s_\lambda=A_{\lambda+\delta}\).
It evaluates `jacobiTrudi_mul_baseAlternant` at the \(z_{i,a}\) for the nonnegative weight
obtained by subtracting the last entry in each factor. Factoring the corresponding integer
power of \(z_{i,a}\) from each column recovers the determinant twist in `torusSchurValue`.
[Macdonald, *Symmetric Functions and Hall Polynomials*, 2nd ed., I §3, (3.1) and (3.4),
pp. 40–41](https://math.berkeley.edu/~corteel/MATH249/macdonald.pdf#page=51)

For the Fourier monomial \(m_k(\theta)=\prod_{i,a}z_{i,a}^{k(i,a)}\), expanding the
determinants and reindexing the two finite permutation sums gives
\[
D(\theta)\sum_{w\in W}m_k(w\theta)
  =\sum_{w\in W} A_{\delta+k\circ w^{-1}}(\theta).
\]
Here \(w^{-1}\) in the exponent acts on the coordinate indices. An alternant with repeated
exponents in one factor has equal rows and vanishes. Otherwise sorting the exponents in
decreasing order gives a strictly decreasing integer tuple in each factor. Subtracting
\(\delta\) from each sorted tuple gives a non-increasing weight. Row permutation and the
cross-multiplied identity thus express each summand as \(D\) times a signed Schur function
or zero.

Each factor of \(D\) is a Vandermonde determinant with transposed and reversed indices.
On the half-open period box, the circle coordinates coincide within a factor exactly when
the corresponding angles agree. Each such equality defines a proper linear subspace of
the angle space, and the finite union of these subspaces has Lebesgue measure zero.
Cancelling \(D\) almost everywhere expresses the Weyl orbit sum as a finite linear
combination of Schur functions. Each Schur function is continuous and bounded on the
closure of the box, so the Schur pairing hypothesis applies to the combination by
linearity. Weyl permutations preserve the restricted product measure and the density.
The pairing with the orbit sum is therefore \(|W|\) times the ordinary Fourier pairing.
It follows that every Fourier pairing vanishes.

## Fourier uniqueness for integrable densities

The coordinate quotient from the period box to a product of additive circles transports
restricted Lebesgue measure to product Haar measure. The proof uses the representatives
in \((0,2\pi]\), whose box agrees almost everywhere with the specified box. Rescaling
each circle to period one identifies these monomials with Mathlib's `UnitAddTorus.mFourier`.
Pairing the transported density with a continuous function gives a continuous linear
functional for the supremum norm. The uniform density of the span of `mFourier` forces
the functional to vanish. For each closed set, continuous thickened indicators bounded
by one tend pointwise to its indicator. Dominated convergence gives zero integral over
each closed set, which forces the density to vanish almost everywhere. The
measure-preserving quotient transfers this equality back to the period box.

At rank zero both the Schur test of weight zero and every Fourier monomial are the
constant one by the empty determinant and product conventions. The same Fourier
uniqueness argument applies.
