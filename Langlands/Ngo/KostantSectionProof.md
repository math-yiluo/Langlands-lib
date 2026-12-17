# The split Kostant section

`Langlands.Ngo.kostantSection` proves `KostantSectionStatement` using
`principalBorelDecomposition`, `toralPolynomiality` and `toralJacobian`
in `Langlands.Ngo`. The result is the split slice isomorphism in
Ngô Bảo Châu, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math.
IHÉS **111** (2010), §1.2, p. 9, Lemma 1.2.1 and (1.2.2).

Let $p$ be a split pinning over a field $k$ satisfying `GoodCharacteristic`.
The hypothesis `IsCharacteristicMap p χ` supplies a Chevalley restriction
isomorphism $e$ from the adjoint invariants to the Weyl invariants $C$ and
identifies $\chi$ with the characteristic map for $e$.

## Restriction to the slice

`Kostant.sliceMap_bijective` in `Langlands.Ngo.KostantRestriction`
chooses a graded basis $c_j$ of $\mathfrak g^{x^+}$ and proves bijectivity
of the algebra map
$$
  \rho\colon k[\mathfrak g]^G \longrightarrow k[X],
  \qquad P\longmapsto P\left(x^-+\sum_j X_j c_j\right).
$$
The index set has size equal to the full character rank. For homogeneous
toral generators of degrees $d_i$, let $P_i$ be their inverse images under
$e$. Adjoin toral variables $Y$ to form the family
$$
  Q_i(X,Y)=P_i\left(x^-+\sum_j X_j c_j+\sum_j Y_j v_j\right)
$$
where the $v_j$ give toral coordinates. The principal action gives $Q_i$
weighted degree $d_i$ for weights $h_j+1$ on $X_j$ and $1$ on the $Y_j$,
where $h_j$ is the grade of $c_j$.

At $(0,Y)$ the graded Borel decomposition and infinitesimal invariance
put the toral derivative columns in the span of the $X$ derivative columns.
Contraction identifies the toral derivative matrix there with the Jacobian
of the toral generators. The toral Jacobian formula gives nonvanishing of
its determinant. Thus the $X$ derivative matrix has nonzero determinant
there as well. The same formula and the graded dimensions give
$\sum_i d_i=\sum_j(h_j+1)$, so this last determinant has weight zero
and is constant. The linear part of $Q(X,0)$ is therefore invertible.
Induction on the positive weights recovers all variables from $Q(X,0)$.
The resulting surjective polynomial endomorphism is injective by
Noetherianity. This proves the claim about $\rho$ in the chosen generators.

## The inverse over every test algebra

`Kostant.existsUnique_isKostantSection_of_bijective` in
`Langlands.Ngo.KostantRetraction` applies to this same basis and evaluation
map. Put $\psi=\rho\circ e^{-1}\colon C\to k[X]$. The point
$$
  x^-+\sum_j \psi^{-1}(X_j)c_j
$$
over $C$ defines a morphism $\epsilon$ from $\operatorname{Spec} C$ to the
Lie scheme. The equation $\psi^{-1}\circ\psi=1$ gives
$\chi\circ\epsilon=1$. For any commutative $k$-algebra $A$, a point in
the slice is obtained by substituting coefficients in $A$ for the $X_j$.
The other inverse equation $\psi\circ\psi^{-1}=1$ shows that
$\epsilon\circ\chi$ fixes each such point. Conversely, every value of
$\epsilon$ lies in the slice by change of coefficients. This proves the
fixed point characterization even for nonreduced $A$. Uniqueness follows
from `IsKostantSection.unique`.
