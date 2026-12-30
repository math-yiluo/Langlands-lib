# Proof of the p-adic same-Levi gallery reduction

`Langlands.Endoscopy.GenericIntertwining.padicSourceGallery` proves
`PadicSourceGalleryStatement`. At a purely imaginary parameter, let \(H(P,Q)\)
be the chosen normalized map from sections at \(P\) to sections at \(Q\).
The theorem gives
\[
H(P,P)=\mathrm{id},\qquad H(Q,R)\circ H(P,Q)=H(P,R)
\]
for all parabolics in `parabolicsWithLevi std M`. It assumes the existence
of normalized values and the two generic identities for first steps of
length zero or one specified in [the statement](PadicSourceGallery.md).

This is the source same-Levi composition used in the p-adic application
of AGIKMS, arXiv:2410.13504v3, §1.7, Proposition 1.7.2, pp. 25–26.
In Appendix A.6, pp. 151–152, the three parabolics on the source side
are \(P_1\), \(w_1^{-1}P_2\) and \((w_2w_1)^{-1}P_3\). The Weyl translations
and their cocycle law are separate from this gallery argument.
The source is `agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.

## The scalars

Write \(A,B,C\) for the sets of Levis separating \(P,Q\), \(Q,R\) and
\(P,R\), respectively. An element of \(C\) must separate one of the first
two pairs, since equality of intersections with that Levi is transitive.
The chamber axioms give finiteness of the separating sets. If the distances
add, then \(|C|=|A|+|B|\), so \(C=A\sqcup B\). On \(A\) the intersections
with \(Q\) and \(R\) coincide, and on \(B\) those with \(P\) and \(Q\)
coincide. Thus `onChambers_additive` splits the product of the factors, with
the correct arguments for each factor.

Every weight occurring in a Levi factor is the restriction of a coroot.
The positivity witness in `leviWeights` gives a point of the split center
where this restriction is nonzero. For such a weight \(\beta\), the
assumption on `wt` makes the block exponent \(b_\beta\) surjective onto
\(\mathbb C\), by varying one coordinate. Both \(b_\beta\) and
\(1+b_\beta\) are analytic and surjective. Pulling the entire spectral
denominator back by either map therefore gives an analytic function that
is nonzero somewhere. Its nonvanishing locus is dense and open. On the
intersection of the two loci, both \(L\)-values are nonzero because they
are reciprocals of the respective denominators. The two \(\varepsilon\)-values
in `rankOneFactor` are units.
`nonzero_onChambers` intersects these open sets over the finite set of
nonzero restricted coroots. This single dense open set works for every
pair of chambers, even when the set of parabolics is infinite.

## Passing individual products to a regular value

`SameLeviFamily.IsNormalizedValue.first_step` works over a complex normed
parameter space. Take the holomorphic representative \(T\) of the
normalized value at \(z_0\). For a section at \(z_0\), choose a flat
extension. Test its images under one or two maps of \(T\) by evaluation
at \(k\in K\) followed by a complex linear functional on the inducing
space. Flat families give constant tests. Holomorphy expresses a single
image locally as a finite sum of flat families with analytic coefficients.
For a double image, distribute the second map over this sum and apply the
single-image result to each term. Thus all the scalar tests are continuous
at \(z_0\).

Fix one additive triple or one pair for the reverse product. Intersect its
dense open set with the scalar locus of additivity and nonvanishing. The
result meets the open set where \(T=r^{-1}I\) in every neighborhood of
\(z_0\), since the closure of that latter open set contains a neighborhood
of \(z_0\). On this intersection the scalar splitting gives the normalized
forward product, or cancellation in the Plancherel identity gives the
reverse product equal to the identity. Continuity yields equality of the
tests at \(z_0\). The algebraic dual separates vectors, and \(G=P K\)
for the target parabolic determines a section from its restriction to
\(K\). This argument uses each local identity separately.

## From one crossing to arbitrary products

`SameLeviFamily.of_first_step` first applies the two identities on the
diagonal. The diagonal operator equals its square, and the square is the
identity. For adjacent \(P,Q\), their distances to \(R\) differ by one.
In one orientation the forward identity already gives the required
composition. In the other, split the map from \(Q\) to \(R\) through
\(P\), then cancel the two opposite maps between \(P\) and \(Q\).

Induct on \(d(P,Q)\). At zero use the diagonal result. At positive distance
choose the first neighbor on a shortest gallery to \(Q\), split the map to
\(Q\) there, apply the induction hypothesis to the remaining gallery, and
use the adjacent composition just proved. This gives multiplicativity for
all triples.

Finally, at any purely imaginary \(z_0\), existence lets the proof choose
a normalized value. Its extension by zero outside the prescribed pairs
still agrees with its representative on those pairs. Applying both lemmas
to this choice proves `SameLeviFamily.SourceAxisLaws`.
