# Detecting the table operator on two parabolic cosets

`Langlands.Endoscopy.Tempered.twoCosetDetection` proves
[`TwoCosetDetectionStatement`](TwoCosetDetectionStatement.md). Write
$G=H\sqcup\epsilon H$ with $H=G^\circ$, $\epsilon^2=1$ and
$h\epsilon=\epsilon c(h)$. Let $Ef$ denote extension of a test on $H$ by
zero to $G$, and put $f^+=(f+f\circ c^{-1})/2$.

## The paired map on sections

Fix a residual occurrence $b$. Write $\rho_b$ for the full induction and
$Y_b$ for the induction inside $H$. The inducing action includes the half
modulus before restriction. Let $A_b$ be the full paired self-map and $T_b$
the given connected self-intertwiner.

Since the parabolic lies in $H$, `twoPieceInduction` gives an
$H$-intertwiner $j$ extending sections by zero. Its two inverse identities
make the following map bijective (`ConjugatePieces`).

$$J(x,z)=jx+\rho_b(\epsilon)jz.$$

The proof of `decompose` evaluates $A_b jF$ at each point of $G$. On $H$,
`OnSections` identifies the value after the paired Levi equivalence with
$(T_bF)(h)$. Off $H$, the normalized operator has zero output on $jF$ and
the Levi equivalence sends zero to zero. Thus $A_b j=jT_b$. The connected
lift is part of the data. Once these section identities are assumed, no
further property of its representative is needed.

Since $A_b$ commutes with $\rho_b(\epsilon)$, we have
$A_b J(x,z)=J(T_bx,T_bz)$. At the distinguished occurrence $b_0$,
surjectivity of $A_{b_0}$ gives a preimage of $jy=J(y,0)$. Write this
preimage as $J(x,z)$. Injectivity of $J$ implies $(T_{b_0}x,T_{b_0}z)=(y,0)$,
so $T_{b_0}$ is surjective (`first_surjective` and `onto`).

## The factor of two

Use the ambient Haar measure on $G$ and its restriction on $H$. In
`tracePieces`, `isAdmissible_restrict_openSubgroup` gives admissibility of
$\rho_b|_H$. Applying `cosetRestriction` at the identity replaces the
ambient trace on $Ef$ by the restricted trace on $f$. Under $J$ the two
$H$-actions are $Y_b$ and $Y_b\circ c$. Since $c$ preserves the restricted
measure, `Restriction.pieces_trace` gives the finite-rank trace identity

$$
\operatorname{tr}(\rho_b(Ef) A_b)
=\operatorname{tr}(Y_b(f)T_b)+\operatorname{tr}(Y_b(f\circ c^{-1})T_b)
=2\operatorname{tr}(Y_b(f^+)T_b).
$$

Here a representation evaluated on a test denotes its integrated action.
For the even orthogonal row `ECR.Kind.index` is two. The lemma `table`
distributes its reciprocal across the sum in `Operators.value` and cancels
the factor of two for each occurrence, retaining all multiplicities. Writing
$R$ for the table value at the given presentation and word, we obtain

$$R(Ef)=\sum_b\operatorname{tr}(Y_b(f^+)T_b).$$

Applying $h\epsilon=\epsilon c(h)$ twice yields $c^2=1$. Consequently
$(f^+)^+=f^+$ by pointwise expansion (`avg_idem`). Applying the formula
also to $f^+$ gives $R(Ef^+)=R(Ef)$.

## An invariant detecting test

The admissible $Y_b$ have finite irreducible splittings. Only $Y_{b_0}$
has nonzero $(U,\chi)$-functionals, and these form a line. The automorphism
$c$ acts on $U$ by the specified automorphism preserving $\chi$. With the
surjectivity just proved, [`invariantOperatorNonvanishing`](InvariantInductionProof.md)
gives $f^+=f$ with $\sum_b\operatorname{tr}(Y_b(f)T_b)\ne0$. The trace
formula above therefore yields $R(Ef)\ne0$.

The invariant test lemma rescales the operators by the inverse of a nonzero
Whittaker eigenvalue and restores the scalar after interpolation. The
argument leaves that eigenvalue undetermined. It uses no final stabilization
in the same degree, target local intertwining relation or co-tempered case.
