# The pinned nilpotent stabilizer on geometric points

`Langlands.Ngo.PrincipalCentralizerBorelStatement` uses a split pinning
`p` of a connected reductive group \(G\) over an algebraically closed field
\(k\) satisfying `GoodCharacteristic k p.base`. If a point \(g\in G(k)\)
fixes the sum \(e\) of the pinned positive simple root vectors under the
adjoint action on the dual-number Lie algebra, then
\[
  g\in P_G(\nu)(k), \qquad \nu=\texttt{p.positiveGm}.
\]
Here `p.latticePairing_root_positiveCocharacter` identifies the pairing
against each root with its height times the strictly positive integer
`p.positiveScale`. Thus the sign is the one defining the positive Borel.
Membership in `Dynamic.parabolic` says that the conjugation orbit
\(t\mapsto\nu(t)g\nu(t)^{-1}\) extends to the affine line. For a torus,
\(e=0\) and all these orbits are constant.

The statement concerns points over the algebraically closed field only.
It asserts neither subgroup containment over nonreduced tests nor
centrality of the limit. It is stated here without a proof.

## Origin of the statement

In Springer, *Some arithmetical results on semi-simple Lie algebras*,
§5.1 and Lemma 5.3, pp. 136–137, the group is semisimple. Nonzero simple
coordinates in the positive nilpotent Lie algebra give uniqueness of the
containing Borel and a factorization of the centralizer into the centre
and a subgroup of the positive unipotent group. These imply containment
in the Borel. The pinned sum has exactly these nonzero simple coordinates.
The proof there refers to the argument of Lemma 4.3, p. 131, for group
elements. The corresponding Bruhat argument in the Lie algebra uses that
the positive Borel preserves nonvanishing of all the simple components and
that a Weyl element sending every simple root to a positive root is trivial.
This argument uses the roots of the reductive group and allows the full
central torus. The Lean target takes just the containment step with the
standing characteristic bound.

* Springer, `springer-1966-arithmetical-semisimple-lie-algebras`,
  SHA-256 `4060ddaed90b130d6fbaf5f3e8acf17f580e1ce64329f94c5db1e0275c3636a1`,
  locators as above.
* Ngô, *Le lemme fondamental pour les algèbres de Lie*, §§1.1–1.2,
  pp. 8–9 (bound and pinned sum), §2.3, Proposition 2.3.1 and
  Corollary 2.3.2, p. 32 (application to components),
  `ngo-2010-fundamental-lemma-published`, SHA-256
  `63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`.
