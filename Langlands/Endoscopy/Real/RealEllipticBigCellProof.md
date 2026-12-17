# Opposite Bruhat covering for Kostant diagonalizers

`Langlands.Endoscopy.Real.realEllipticBigCell` proves
[`RealEllipticBigCellStatement`](RealEllipticBigCellStatement.md).
Let $(b,t)$ be a Borel pair in a connected reductive group $G$ over an
algebraically closed field $k$. Put $D=\texttt{normalizerPoints}\ t$.
For subgroups $U,V$ of $G(k)$ satisfying `EllipticBigCell.Radicals b t U V`,
the conclusion is the covering $G(k)=U D V$ used by
`EllipticBigCell.RootSupport.normalize`.

Choose $w\in D$ with $w^{-1}Uw\subseteq V$ by `Radicals.longest`.
For any $g\in G(k)$, apply
[`absoluteBruhatCovering`](../../GroupScheme/Absolute/BruhatCoveringProof.md)
to $g w^{-1}$ to get $x,y\in B(k)$ and $n\in D$ with
$$
g w^{-1}=b(x)\,n\,b(y).
$$
Apply `Radicals.factor` to $x$ and $y^{-1}$, obtaining
$b(x)=u_1d_1$ and $b(y^{-1})=u_2d_2$ with $u_i\in U$ and $d_i\in D$.
Since composition with the Borel homomorphism preserves inverses
(`GrpObj.inv_comp`), this gives $b(y)=d_2^{-1}u_2^{-1}$. Factoring the
inverse thus puts the two normalizer terms $n$ and $d_2^{-1}$ next to
each other. Multiplying on the right by $w$ and regrouping gives
$$
g=u_1\,(d_1 n d_2^{-1}w)\,(w^{-1}u_2^{-1}w).
$$
The middle factor belongs to $D$ by the subgroup laws. Since $u_2^{-1}$
belongs to $U$, the choice of $w$ puts the final factor in $V$.
