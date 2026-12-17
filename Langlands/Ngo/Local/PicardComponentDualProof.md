# From the boundary image to character descent

`Langlands.Ngo.Local.picardComponentDual` proves
[`PicardComponentDualStatement`](PicardComponentDual.md). It deduces the
duality of Ngô, *Le lemme fondamental pour les algèbres de Lie*,
Proposition 3.9.2, pp. 50–53, from the component sequence and the
neutral identification in §3.9. The source is
`ngo-2010-fundamental-lemma-published`, SHA-256
`63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`.

The proof uses two results proved elsewhere in the Library. The first
is `picardDual` (module `Langlands.Ngo.Local.PicardDualProof`), the
proof of [`PicardDualStatement`](PicardDual.md), which dualizes the
quotient descriptions of the two component groups. The second is
`diagonalComponentProjection_surjective` (module
`Langlands.Ngo.Local.DiagonalComponentsProof`): over an algebraically
closed field, every character of the torsion subgroup of an abelian
group is the restriction of a character of the whole group. The cameral formulas are not proved here. They enter as the
hypothesis `CameralCentreFormula` of the statement.

## Notation

Let \(K\) be algebraically closed and \(L/K((t))\) finite. Write \(Y\)
for the cocharacter lattice, \(\pi:I\to W\) for the inertia action,
\(M=Y_I\) for the inertia coinvariants and
\(N=\operatorname{im}(\text{coinvariantMap})\) for the auxiliary image.
Let \(f\) be the given class homomorphism on generic fixed Weil points.
Let \(\delta:T\to H\) and \(p:H\to G\) be the given group maps. Write
\(P_0=\pi_0H\) and \(P=\pi_0G\), with \(g:P_0\to P\) the component map,
\(\partial:T\to P_0\) the boundary and \(e:P_0\simeq M\) the given
identification.

## Four auxiliary lemmas

* `compare_quotients`. Let \(g:X\to Y\) and \(a:X\to Z\) be surjective
  group homomorphisms with \(g(x)=1\iff a(x)=1\) for all \(x\). Then
  there is a unique isomorphism \(d:Y\simeq Z\) with \(d\circ g=a\).
  The map \(a\) descends along \(g\) by `MonoidHom.liftOfSurjective`.
  The descended map is injective because \(g(x)=g(y)\) means
  \(g(xy^{-1})=1\), hence \(a(xy^{-1})=1\). It is surjective since
  \(a\) is. Uniqueness follows from surjectivity of \(g\).
* `descend_along_equiv`. Let \(b:X\to P\) and \(a:X\to Y\) be
  homomorphisms and \(d:P\simeq Y\) an isomorphism with \(d\circ b=a\).
  For every character \(\kappa:X\to k^\times\) of \(X\) over a field
  \(k\), \(\kappa\) has a unique lift along \(b\) if and only if it
  has a unique lift along \(a\). Precomposition with \(d^{-1}\) and with
  \(d\) gives inverse bijections between the characters of \(P\) and of
  \(Y\). They preserve the equation specifying a lift.
* `lift_central_character`. Let \(K\) be algebraically closed, \(Z\)
  an abelian group and \(z\) a character of the torsion subgroup of
  \(Z\) over \(K\). Then some
  \(\chi:Z\to K[[t]]^\times\) has constant term restricting to \(z\)
  under `diagonalComponentProjection`. By
  `diagonalComponentProjection_surjective`, \(z\) is the restriction of
  some \(\psi:Z\to K^\times\). Take \(\chi=C\circ\psi\), where \(C\) is
  the embedding of constant series. Its constant term is \(\psi\).
* `realizes_of_exact`. Let \(j\) be a torsion identification and
  \(c=\)`centreToCoinvariants` for \(j\). Let \(g:P_0\to P\) be
  surjective and \(e:P_0\simeq M\) an isomorphism. Suppose that for
  every \(x\in P_0\), \(g(x)=1\) is equivalent to
  \(\operatorname{coinvariantMap}(e(x))=0\) and also to
  \(e(x)\in\operatorname{im}c\). Then `RealizesPicardDual` holds for
  \(j\), \(g\) and \(e\). The next section gives the proof.

## Proof of `realizes_of_exact`

Write \(a:Y\to M\) for the projection and \(q:M\to N\) for the
restriction of `coinvariantMap` to its image. The map \(q\) is
surjective. Its kernel is the kernel of `coinvariantMap`. The
homomorphisms \(g\) and \(q\circ e\) on \(P_0\) are both surjective. By
the first hypothesis they have the same kernel. `compare_quotients`
gives the unique isomorphism \(d:P\simeq N\) with
\(d(g(x))=q(e(x))\). The injections \(e\) and \(d\) into groups of the
lattice universe give smallness of \(P_0\) and \(P\).

Let \(b=g\circ e^{-1}\circ a\) be the actual map from \(Y\) to \(P\).
Then \(d\circ b\) equals `auxiliaryProjection`, since
\(d(g(e^{-1}(a(y))))=q(a(y))\). Exactness of \(e^{-1}\circ c\)
followed by \(g\) is the second hypothesis, transported through
\(e^{-1}\).

Apply the second part of `picardDual` to \(q\), with the kernel
criterion just used. Its first two clauses on characters say: a
character of \(Y\) has a unique lift along \(Y\to N\) exactly when the
inertia image lies in `dualRootWeyl` of the character, and over
\(\mathbb C\) exactly when \(\pi\) factors uniquely through
`kappaWeyl`. `descend_along_equiv`, applied to \(b\),
`auxiliaryProjection` and \(d\), transfers both criteria to lifts along
\(b\), that is, to characters of \(P\) itself.

For the conclusions over a base ring \(A\), apply the first part of
`picardDual` to the identity of \(M\). This gives that the dual of
\(a\) is a closed immersion and represents the inertia invariants of the
dual torus, with unique lifts. The second part of `picardDual` gives
that the dual of `auxiliaryProjection` is a closed immersion. Its
annihilator clause is applied with the identity of \(M\), the map
\(q\), and \(c\) regarded as an additive map from the centre
components. Its exactness hypothesis \(q(m)=0\iff m\in\operatorname{im}c\)
follows from the two hypotheses of the lemma at \(e^{-1}(m)\). The
annihilator clause gives that the dual of \(q\) is a closed immersion,
that its composite with the dual of \(a\) is the dual of
`auxiliaryProjection`, and that it represents the points killed by the
dual of \(c\), with unique lifts.

## Proof of the theorem

By the hypothesis `CameralCentreFormula`, there is a torsion
identification \(j\) satisfying the coordinate torsion conditions, such
that every quotient map obeying the coordinate formula has the listed
properties. The hypothesis that \(f\) satisfies `HasCameralClass` at
every point is that coordinate formula, with its quantifiers reordered.
Two of the resulting properties are used. The class of the restriction
of the integral central section given by \(\chi\) is \(c\) applied to the
component of the constant term of \(\chi\). An element \(m\in M\) lies in
the kernel of `coinvariantMap` exactly when it is the class of such a
restriction. The hypothesis on \(f\) and the torsion conditions of \(j\)
together give `IsCameralPair` for \(f\) and \(j\).

Exactness of the component sequence and injectivity of \(e\) give, for
\(x\in P_0\),
\[
  g(x)=1\iff e(x)\in e(\operatorname{im}\partial).
\]
By the hypothesis on the boundary, \(e(x)\in e(\operatorname{im}\partial)\)
means that \(e(x)\) is the class of the restriction of an integral central
section. By the kernel property this is equivalent to
\(\operatorname{coinvariantMap}(e(x))=0\). This is the first conclusion.

The transported boundary image equals \(\operatorname{im}c\). One
inclusion is the central class formula. For the other, let \(z\) be a
centre component. `lift_central_character` gives a central character
\(\chi\) over \(K[[t]]\) with constant term of component \(z\). The
central class formula then says that the class of the corresponding
section is \(c(z)\).

Finally, both hypotheses of `realizes_of_exact` hold. The first is the
first conclusion. The second follows from the display above and the
equality of images. The lemma gives `RealizesPicardDual` for \(j\).
