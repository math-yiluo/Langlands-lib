# Finiteness via polar decomposition and local square roots

`Langlands.Endoscopy.MW.matrixCocyclesFinite` proves
`MatrixCocyclesFiniteStatement`. This is the matrix finiteness argument for
the index set of real K-groups in Mœglin and Waldspurger, *Stabilisation de
la formule des traces tordue*, vol. 1, I.1.11, p. 17.

* Write $g=up$ in $H$ with $u$ unitary and $p$ positive definite using
  `exists_unitary_posDef_factors`. Conjugating $g^*g=p^2$ by entrywise
  conjugation $\sigma$ and using $\sigma g=g^{-1}$ gives
  $(\sigma p)^2=u p^{-2}u^{-1}$. Uniqueness of the positive square root gives
  $\sigma p=u p^{-1}u^{-1}$ and hence $\sigma u=u^{-1}$. Choose the positive
  square root $w$ of $p$ in $H$ by `exists_positive_sqrt`. The same uniqueness
  gives $\sigma w=u w^{-1}u^{-1}$. Twisting $g$ by $\sigma w$ yields $u$.
* In any closed linear group over the reals in a finite-dimensional normed
  algebra, `local_root` uses the exponential chart at the identity from
  `isExpLieAlgebra_of_isClosed`. Halving in the chart and exponentiating
  gives a map $r$ tending to $1$ at $1$. Both $r(z)^2=z$ and $r(t^2)=t$
  hold near $1$, by the one-parameter subgroup law.
* For cocycles $y$ near $x$, put $t=r(y x^{-1})$. Then $x\sigma(t)x^{-1}$
  and $t^{-1}$ have equal squares. Both lie in the neighborhood where $r$
  recovers a matrix from its square. Thus $x\sigma(t)x^{-1}=t^{-1}$, so
  twisting $y$ by $t^{-1}$ yields $x$.
* The unitary subgroup is compact by `isCompact_unitarySubgroup`. Its
  cocycles form a closed subset by continuity. A finite subcover by the
  neighborhoods just obtained supplies centers representing every unitary
  cocycle. Composing the two twists covers all cocycles in $H$.
