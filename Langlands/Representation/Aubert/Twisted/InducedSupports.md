# Component models of smooth induction

This module supplies the restriction calculations underlying AGIKMS, *Local
intertwining relations and co-tempered A-packets of classical groups*,
arXiv:2410.13504v3, Appendix B, Proposition B.3.2. It uses the smooth induction by
right translation of `Induction.Definitions`. Throughout, the coefficient $\sigma$ is
the action of the parabolic itself. For normalized induction use the inflated Levi
representation twisted by the half modulus, as in `normalizedSmoothInduced`.

Let $K$ be an open subgroup of index two in $G$, with $\epsilon$ an involution
outside it. `SupportModel` realizes the image of a projection exchanged with its
complement as a $K$-representation, by an inclusion $i$ and a retraction $r$.
For two such models `compare` sends $ix$ to $i'ax$ and $\epsilon ix$ to
$\epsilon i'ax$, given a $K$-equivalence $a$ of the models. The proof extends
$i'ar$ and $ia^{-1}r'$ by `SupportMap.equiv` and uses the retraction laws.
`hom_ext` shows that equality of full-group maps can be checked on the first inclusion.

* For $P\subseteq K$, `inducedModel` takes the model to be smooth induction from
  $P\cap K$ to $K$ with the restricted action. Restriction of functions is $r$,
  and extension by zero is $i$. Left multiplication by $P$ preserves $K$ and its
  complement. The same holds for right multiplication by the open stabilizer in
  $K$, whose image in $G$ is open. Thus extension by zero gives a smooth covariant
  function. The composite $ir$ keeps the values on $K$ and vanishes off $K$.
  Right translation by $\epsilon$ exchanges the two supports, so the conjugate
  projection is complementary. `inducedModel_map` proves compatibility with
  coefficient intertwiners by evaluating separately on the two components.
* For $\epsilon\in P$, every element factors in $PK$. `stableModel` applies
  `openSubgroupInductionEquiv` to this factorization. Writing $r$ for this single
  restriction isomorphism, `stableModel_epsilon` computes
  $$r(\epsilon f)(k)=f(k\epsilon)=\sigma(\epsilon)(rf)(\epsilon k\epsilon).$$
  This is left covariance and $\epsilon^2=1$. It uses the full inducing action
  and remains valid if the restriction of the coefficient is reducible.

The constructions use no irreducibility, finite-length or rank hypothesis. They
address restriction and the extension of a comparison on one exchanged support.
They do not assert compatibility of a connected induction comparison with the
outside operator in the single-model case.
