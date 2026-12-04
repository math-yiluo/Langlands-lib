# Adjointness of the Levi centre for the regularized Levi integral

The module `Langlands.Global.AdelicLeviRegularizedPairingCentreAdjointProof` proves
`Langlands.Global.LeviRegularizedPairingCentreAdjointStatement` as the theorem
`leviRegularizedPairingCentreAdjoint`. The statement and its sources are described on
its own page. Fix the ambient data: the connected reductive group \(G\), the maximal
split torus and generic cocharacter, the relative root data, the compact subgroup
\(K\), a closed matrix realization of \(G\) and a smooth structure on \(G\). For these
data the theorem gives one real threshold \(c_0\), independent of everything below,
with the following property.

Let \(Q\) be a standard parabolic with Levi \(M_Q\). Fix a Haar measure on
\(M_Q(\mathbb A)\), linear coordinates on the real character space of \(Q\), and a
continuous compactly supported weight \(\beta\). Let \(x,x'\) be complex character
parameters of \(Q\) with \(x+\overline{x'}=0\). Let the truncation parameter \(T\) satisfy
\(\alpha(T)>c_0\) for every simple relative root \(\alpha\). Give \(M_Q\) a smooth
structure with the commutator law for its directional derivatives, and let \(z\) be
central in the complexified enveloping algebra of \(M_Q(F_\infty)\), with Hermitian adjoint
\(z^*\) (`adelicCenterAdjoint`). The hypotheses on the functions are these.

- \(\varphi\) and \(\psi\) are automorphic on \(Q(F)U_Q(\mathbb A)\backslash G(\mathbb A)\).
  Under the canonical split centre of \(M_Q\) they transform by the characters with
  parameters \(x\) and \(x'\).
- At every standard \(R\subseteq Q\), their constant terms are finite sums of
  polynomial orbits with a common degree bound. Every pair of labels passes the
  normalized edge test of `relativeTruncatedInnerProductExponent` on the edges of the
  relative chamber.
- For every \(g\in G(\mathbb A)\) the function \(m\mapsto\varphi(mg)\) on
  \(M_Q(F_\infty)\) is smooth, and \(\varphi'(g)\) is the value at \(1\) of its derivative
  by \(z\). Likewise \(m\mapsto\psi(mg)\) is smooth, and \(\psi'(g)\) is the value at \(1\)
  of its derivative by \(z^*\).

Let \(v\) be a value at \(\omega=0\) of the regularized Levi integral of
\((\varphi',\psi)\), and \(v'\) one of \((\varphi,\psi')\), both in the sense of
`ArthurTruncation.HasRegularizedLeviTruncatedInnerProduct` with the same \(T\), measure,
coordinates, weight and exponents \(x,x'\). Then \(v=v'\).

## Proof

The auxiliary lemma `hasLeviCentreLeftAction_of_standard_formula` rewrites the pointwise
formula of the statement, which uses the standard Levi and parabolic morphisms, as the
relation `HasLeviCentreLeftAction` for the composite Levi inclusion.

If the matrix embedding has size \(0\), the adelic group is a single point
(`subsingleton_adelicGroupPoints_of_closed_zeroMatrix`). The threshold \(0\) works, by
`eq_regularizedLeviCentre_of_subsingleton` from
`Langlands.Global.AdelicLeviRegularizedCentreZeroSize`. There the adjoint character of
the constant line gives equal twisted kernels. Their integrals do not depend on the
twist because the height vanishes, and the identity theorem for meromorphic functions
gives equal values.

If the size is positive, `exists_regularizedLeviCentreAdjoint` from
`Langlands.Global.AdelicLeviRegularizedCentreAdjunction` gives a threshold for each
standard parabolic. The threshold of the theorem is the maximum over the finitely many
standard parabolics. For a given parabolic \(S\), the proof then makes three
identifications.

- The standard index of the family (`finsetIndex`) has the set \(S\) as its value
  (`finsetIndex_val_eq`). The lower indices \(R \subseteq S\) satisfy
  `lowerLeviFinsetIndex_le`.
- The statement allows an arbitrary smooth relative dimension for the Levi. It is
  identified with the dimension used by the family by
  `GroupScheme.Lie.dimension_eq_of_smoothOfRelativeDimension`. The centre element and
  its two left-increment relations transfer along this identification.
- The normalized edge test on pair exponents is restated for the indices of the family
  by matching the root sets of \(R\).

With these identifications, the conclusion of `exists_regularizedLeviCentreAdjoint` is
exactly the required equality of the two regularized values.

The adjunction module compares one-factor truncated pairings on norm-one Levi slices.
The all-root term of the integrated cutoff continues the twisted lower-Levi term. The
remaining terms have nonzero exponents under the edge test, so sampling finitely many
regular truncation parameters annihilates them. Differentiating the sampled pairings
gives the adjunction for the Levi centre. The split-centre weight multiplies both
coefficients by the same scalar, and uniqueness of the regularized value identifies
the results.

## Provenance

The sources of the statement are given on the page of
`Langlands.Global.LeviRegularizedPairingCentreAdjointStatement`. These are Lapid's
regularized integral on \(M_Q\) and the equivariance of regularized periods in Zydor's
Theorem 4.1(4), from which adjunction follows by differentiation. The proof in this
module does not follow that route. It derives the adjunction internally from the
Library's truncation estimates, the one-factor truncated pairing, the uniqueness of
regularized values and `adelicCenterAdjoint`.
