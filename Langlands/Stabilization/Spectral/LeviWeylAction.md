# Rational Weyl action and ordinary regrouping

Fix an inducing parabolic \(X\) of \(G\) with Levi \(M\) over the number
field \(F\). The group `WeylGroup` in `ProperLevi.Torsor` is the quotient
\(W(M)=N_{G(F)}(M(F))/M(F)\) formed in the rational image in the adelic
group. `LeviWeyl.representation` is its action on \(\mathfrak a_M\) in the
height coordinates of \(X\).

## Action on the character dual

`heightChart` is the map from the real dual of the rational characters of
\(M\) to these coordinates. It is an isomorphism by the Levi retraction,
the character comparison for a rational Levi, and the dual coordinates
of the parabolic. It carries the character logarithm to `LeviHeight.height`.

For a geometric twist and a rational twisted normalizer \(u=d\theta\),
`exists_action_on_dual` produces an isomorphism \(e\) of \(M\) inducing
conjugation by \(u\) on the embedded Levi. The proof compares the original
embedding and the embedding followed by that conjugation. The two images
of the rational points coincide. The lemma `iso_of_principal_eq` applies
rational point density in both directions and uses the closed embeddings
to obtain the isomorphism over \(G\). Every real functional occurs as a
character logarithm on the positive split centre of \(M\). Applying the
transport identity of `leviHeightAction` to these points proves that the
height action in this chart is the dual of restriction along \(e\).

`classAction` descends the operator to twisted classes using invariance
under left multiplication by \(M(F)\). For an ordinary normalizer \(n\),
the composite of its operator with the operator of \(u\) transports the
height of a Levi point first along \(u\) and then along \(n\). Uniqueness
identifies this with the operator of \(nu\). For the identity twist,
`ordinaryEquiv` uses the class of \(1\) as base point in the Weyl torsor.
The identity operator transports heights along the identity. Composition
therefore gives a representation, and `classAction_smul` expresses the
corresponding left action on operators for every geometric twist.

## Ordinary indexing and weights

`weylDet` takes the determinant of \(w-1\) on \(\mathfrak a_M/\mathfrak a_G\).
It agrees with the determinant of the corresponding ordinary class.
Restricting `ordinaryEquiv` to nonzero determinants gives `regularEquiv`.

`SemistandardConjugate` consists of rational conjugates of the standard
Levi of \(X\) containing the centralizer of the chosen maximal split torus.
The torus normalizer covers these conjugates by `leviWeylCount`. Two of
its elements give the same subgroup exactly when their quotient belongs
to the stabilizer. Thus `associateEquiv` identifies the stabilizer cosets
with these actual subgroups. The Weyl order identity proves finiteness
of both the orbit and \(W(M)\).

For a fixed rational Levi orbit, label the summands at each semistandard
conjugate by the same regular Weyl index after transport. If their values
agree with \(b\) on the corresponding ordinary classes, `sum_associates`
gives

\[
 \sum_{M'}\sum_{w\ \mathrm{reg}}
 \frac{|W_0^M|}{|W_0^G|}\,
 \frac{a(M',w)}{|\det(w-1\mid\mathfrak a_M/\mathfrak a_G)|}
 = \sum_{q\ \mathrm{reg}} \operatorname{coefficient}(q)\, b(q).
\]

The proof exchanges the two finite sums, counts the conjugates using
`associateEquiv`, and applies `properCoefficient` and `regularEquiv`.
The equality after transport is a hypothesis on complex summands. Applying
this formula to traces also requires the corresponding operator comparison.

This derives the comparison of the indexing in Arthur, *The Endoscopic
Classification of Representations*, §3.1, (3.1.1), p. 124, and the proper
Levi terms in Mœglin and Waldspurger, *Stabilisation de la formule des
traces tordue*, vol. II, X.5.1, pp. 1204–1206. As in `ProperRealization`,
the orbit coefficient uses \(1/|W(M)|\), correcting the factor printed on
p. 1205. See the two formulas in Labesse and Waldspurger, *La formule des
traces tordue d'après le Friday Morning Seminar*, arXiv:1204.2888,
*Formules explicites*, *Développement spectral fin*, proposition
`spectrediscret`.
