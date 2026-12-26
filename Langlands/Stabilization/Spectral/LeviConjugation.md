# Changing the rational Levi representative in the discrete index

Let \(X,Y\) be two inducing parabolics for the same connected reductive group
\(G/F\) over a number field. They may use different induction data. Write
\(L,K\) for the images of their rational Levi groups in \(G(\mathbb A)\).
Suppose \(g\in G(F)\) satisfies \(gLg^{-1}=K\). The parabolics themselves
need not be conjugate by \(g\). In particular \(g=1\) allows two different
parabolic presentations of the same rational Levi image.

## The map on classes

For a geometric twist \(\theta\), `LeviWeyl.conjugateRegular` is the bijection
on regular classes induced by
\[
   d\theta \longmapsto g(d\theta)g^{-1}
       = (g d \theta(g)^{-1})\theta.
\]
The bijection depends on the chosen conjugating element. The underlying
`conjugateNormalizer` is defined by left and right translation. The membership
test at \(gxg^{-1}\) for \(K\) reduces to the test at \(x\) for \(L\).
For the quotient on the left by the Levi, the difference of two translated
representatives is \(g(ed^{-1})g^{-1}\). This gives `conjugateClass` without
choosing any representative of a class. These group calculations require only
that \(\theta\) send rational points to rational points. For a geometric twist
this follows from naturality of the diagonal map.

## Determinants and coefficients

By `iso_of_principal_eq` applied after inner conjugation, the equality of
rational images lifts to an isomorphism of the two Levi groups over \(F\).
Use its map on the real duals of rational characters between the two height
charts. The resulting linear equivalence takes the height of \(m\) to that
of its image. It carries the ambient height subspace onto its counterpart
because conjugation fixes the split centre pointwise.

`exists_conjugating_chart` shows that this same equivalence intertwines the
two actions for every twisted normalizer. Indeed, every height is represented
by a point of the positive split centre of the Levi. On such a representative
the two paths agree by the conjugation formula above and the defining property
of `LeviHeight.action`. Passing to the quotient by the ambient height subspace
conjugates the operators \(d\theta-1\), proving equality of the **signed**
determinants in `classDet_conjugate`. This restricts the bijection to the
regular classes. Given a regular class, both twisted class spaces are
nonempty. Their cardinalities equal the corresponding Weyl orders by the
torsor formula `nat_card_twistedClass`. The bijection identifies these orders,
so `coefficient_conjugate` gives equality of
\[
  |W(M)|^{-1}\,|\det(d\theta-1\mid\mathfrak a_M/\mathfrak a_G)|^{-1}.
\]
The argument does not require a choice of base point when the twisted
normalizer is empty.

## Regrouping the ordinary sum

`sum_presented_associates` uses the semistandard conjugates of the standard
Levi of \(X\) as the outer index. At each label \(j\) supply a presentation
\(Z_j\) and a rational conjugation from the Levi image of \(X\) to its image.
The formula works for any such choices, including presentations of the
individual associates. The inner sum uses the regular classes and determinants
of \(Z_j\). The common factor \(|W_0^M|/|W_0^G|\) is computed at \(X\).
Reindex each inner sum by `regularEquiv` followed by `conjugateRegular`
for the identity twist. Determinant invariance and `sum_associates` from
[LeviWeylAction](LeviWeylAction.md) give the sum over regular classes at \(X\)
with the reciprocal Weyl order above. The complex values must agree under
these bijections. For an application to traces this agreement requires an
operator comparison.

The indexing conventions are those of Mœglin and Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. II, X.5.1, pp. 1204–1206,
and Arthur, *The Endoscopic Classification of Representations*, §3.1,
(3.1.1), p. 124. The reciprocal order follows Labesse and Waldspurger,
*La formule des traces tordue d'après le Friday Morning Seminar*,
*Formules explicites*, *Développement spectral fin*, proposition
`spectrediscret`, with the normalization explained in
[ProperRealization](ProperRealization.md). The transport formulas here are
derived from conjugation and the height action.
