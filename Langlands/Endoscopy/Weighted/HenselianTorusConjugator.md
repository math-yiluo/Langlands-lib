# Conjugacy of maximal tori over a strictly Henselian ring

## Forgetting a base change on points

For rings \(C\to D\to A\) forming a scalar tower and a group scheme \(H\) over \(C\),
`forgetBaseChangeMulEquiv` is the multiplicative bijection
\[
 (H_D)(A)\;\simeq\;H(A)
\]
between the \(A\)-points of the base change \(H_D\) over \(D\) and the \(A\)-points of \(H\)
over \(C\); it is `IntegralModel.forgetBaseChange`, with inverse `ringPointBaseChangeEquiv`.
The accompanying lemmas record that it is natural for homomorphisms \(H'\to H\)
(`forgetBaseChangeMulEquiv_comp`), that it sends the extension of scalars \(D\to A\) of a
\(D\)-point to the extension of scalars of its image (`forgetBaseChangeMulEquiv_affineMap`),
and hence that membership in the image of a homomorphism is preserved
(`exists_forgetBaseChangeMulEquiv_eq_comp_iff`). `forgetBaseChangeMulEquiv_conj_iff` uses these
to turn a point of \(H_D(D)\) conjugating the \(A\)-points of one base-changed subgroup onto
those of another into the corresponding statement for \(H\) and the image point in \(H(D)\).

## Constant points

For a section \(s\) of \(G\) over \(\operatorname{Spec}R\), `affineMap_constantPoint` says that
the \(R\)-point given by \(s\) extends to the \(A\)-point given by \(s\), and
`affineMap_constantPoint_conj` that if \(\operatorname{Int}(s)\circ i_1=i_2\circ\varphi\)
(`innerIso`), then conjugation by this \(A\)-point carries \(i_1\circ y\) to
\(i_2\circ\varphi\circ y\) for every \(A\)-point \(y\) of \(H_1\).

## The conjugacy theorem

`exists_affinePoint_conj_torus_iff`: let \(R\) be a Henselian local ring with separably closed
residue field \(k\), \(G\) a reductive group over \(R\), and \(i_1:T_1\to G\),
\(i_2:T_2\to G\) relative tori maximal on every fibre. There is \(g\in G(R)\) such that, for
every \(R\)-algebra \(A\), conjugation by the image of \(g\) in \(G(A)\) carries
\(i_1(T_1(A))\) onto \(i_2(T_2(A))\).

*Proof.* Both tori split because \(R\) is Henselian with separably closed residue field
(`RelativeTorus.IsTorus.isSplitTorus_of_henselian`). Their residue fibres are maximal tori
(`IsFibrewiseMaximalTorus.fieldPoint`), hence maximal split tori of the residue fibre, which is
connected because \(G\) has geometrically connected fibres. `exists_splitTorusConjugator_of_residue`
then provides a section \(s\) of \(G\) and an isomorphism \(\tau:T_1\simeq T_2\) with
\(\operatorname{Int}(s)\circ i_1=i_2\circ\tau\) (`SplitTorusConjugator.comm`), and
\(\operatorname{Int}(s^{-1})\circ i_2=i_1\circ\tau^{-1}\). Take for \(g\) the \(R\)-point given by
\(s\); `affineMap_constantPoint_conj` applied to \(s\) and to \(s^{-1}\) gives the two
inclusions.
