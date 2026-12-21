# Heights and rational Levi data

`Langlands.Stabilization.Spectral.leviDatum X θ` gives the `LeviDatum` of an `InducingParabolic` presentation $M\to P\to G$. The rational subgroup in the ambient adelic group is `AdelicGroupPoints.rationalSubgroup F G`. The two subgroups of the induced model are the images of $M(F)$ and $U_P(\mathbb A)$ in $G(\mathbb A)$. Naturality of rational points proves the required inclusion of the first subgroup in $G(F)$.

## The real vector space

Use the character space of $P$ to describe $\mathfrak a_M$. The chart `X.e` sends the coordinate vectors $e_i$ to real linear combinations of rational characters of $P$. `LeviHeight.coordinates` pairs each of these combinations with a functional on the character lattice. Thus for $m\in M(\mathbb A)$ the $i$th component of `LeviHeight.height X m` is
\[
  \langle X.e(e_i), H_P(X.l(m))\rangle,
\]
where `characterLog` supplies $H_P$. `centralHeights` models $\mathfrak a_G$ by the real span of the heights of points in the inverse image of `RestrictionSplitCentre.canonicalSubgroup F G`.

## Descent to twisted normalizer classes

For $u=d\theta$, `IsAction` requires a linear endomorphism $B$ preserving this span and satisfying $BH_M(m)=H_M(m')$ whenever conjugation by $u$ sends the image of $m$ to the image of $m'$. `action` chooses the unique such map when it exists, with the identity as a total extension in all other cases. The definition takes an arbitrary automorphism of the adelic group. Existence and uniqueness for algebraic twisted normalizers are separate mathematical obligations. `action_spec` and `action_eq_of_unique` explain how to identify the value given these facts.

The height is additive under multiplication, hence invariant under inner conjugation in $M(\mathbb A)$. For $r\in M(F)$ the condition defining `IsAction` at $rd$ is equivalent to the one at $d$ by conjugating $m'$ by $r$ or its inverse. Consequently even the total extension is constant on left $M(F)$-classes. Also $B-1$ preserves `centralHeights`. These facts let `LeviDatum.classDet` descend the determinant on the quotient.

## Source and convention

This is a coordinate implementation of the indexing data in Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2, X.5.1, pp. 1204–1205 (`moeglin-waldspurger-2016-twisted-stabilization-2`). For the determinant in the weight, the quotient is $\mathfrak a_M/\mathfrak a_G$. The central determinant on $\mathfrak a_G/\mathfrak a_{\widetilde G}$ belongs to the separate test normalization. For one representative per rational conjugacy class the Library uses the reciprocal of the printed $w(M)$ factor on p. 1205, following the orbit count `sum_semistandard_weight` in `Langlands.TraceFormula.TwistedDiscrete.ProperLevi.Weight`. See also `notes/trace-formula/twisted-spectral-estimates.md`.
