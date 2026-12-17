# Semilinear transport and the action on inertia coinvariants

`Langlands.Ngo.Local.CameralTransportStatement` formulates naturality
of the class calculation in Ngô, *Le lemme fondamental pour les algèbres
de Lie*, §3.9, pp. 49–53. The action on the neutral-model component
group is relevant to the Frobenius comparison in §8.2, pp. 143–144.
The statement concerns classes and group actions. It does not assert
the cohomological comparison of Lemma 8.2.4.

For a representation \(\rho\) of \(\Gamma\) on an abelian group \(M\),
a normal subgroup \(I\) and \(F\in\Gamma\), `inertiaCoinvariantAction`
is the automorphism on the multiplicative form of \(M_I\) coming from
the quotient representation of \(\Gamma/I\). It sends \([m]\) to
\([\rho(F)m]\). This formula determines the automorphism and the
automorphism depends only on the coset of \(F\). In particular it
applies to a lift of geometric Frobenius.

For the comparison of branch evaluations, use two based data with
character and cocharacter lattices \(X,Y\) and \(X',Y'\). On each side
there are inertia actions on a finite splitting field and through the
Weyl group. The latter must factor through the former. Assume there
is a tame coordinate and an inertia element inducing a generator on
each field, with primitive eigenvalue. The two fields have the same
degree over their Laurent series fields. A map \(H:L\to L'\) extends
the map on power series induced by \(k:K\to K'\). The fields of
coefficients are algebraically closed.

Use adjoint maps \(b:X'\to X\) and \(d:Y\to Y'\), with \(b(Q')\subset Q\)
on root lattices. Every target inertia element must have a source
element intertwining both actions, via \(H\) on the fields and via
\(b\) on characters. This permits reindexing inertia by conjugation.
Assume the two torsion identifications satisfy `IsCentreTorsion`
in every tame coordinate.

The conclusion gives maps on the character coinvariants, the
character groups of the centres, the cocharacter coinvariants and
the auxiliary images. They respect the torsion identifications,
the centre maps and the projections to the auxiliary images.
The map \(M:Y_I\to Y'_{I'}\) sends \([y]\) to \([d(y)]\).

`HasCameralClass` is the tame formula for one branch character and
one value of the component map, quantified over all coordinates.
For instance, in `CameralCentreFormula` it holds for the generic
branch evaluation of a point \(q\) and its value \(f(q)\).
Whenever \(p'=H\circ p\circ b\) on characters and the two evaluations
have classes \(m,m'\), the statement gives \(m'=M(m)\), written
multiplicatively. Thus the calculation needs no compatible choices
of tame coordinates. The hypotheses on branch evaluations and the
paired lattices specify the geometric transport to which it applies.
