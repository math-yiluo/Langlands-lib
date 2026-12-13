# Covector coefficients of the contravariant dual

Work over a perfect field $k$ of characteristic $p$, with $p$ prime. Let
$C$ be `WittCovector.EventuallyZero p k k` and $W=W(k)$. On $C$,
`fieldFrobenius` is the semilinear automorphism $\varphi$ raising entries
to the $p$th power. Its inverse exists since inverse Frobenius on the field
preserves eventual vanishing.

For a $W$-module $M$ with semilinear operators $F,V$ for Witt Frobenius
and its inverse, `dualF` and `dualV` act on $D=\operatorname{Hom}_W(M,C)$ by
\[
 (F_D u)(x)=\varphi(u(Vx)),\qquad
 (V_D u)(x)=\varphi^{-1}(u(Fx)).
\]
The opposite twists cancel in the argument $x$. Applying the formulas
successively and cancelling the coefficient automorphisms proves
$F_DV_D=p$ from $FV=p$ and $V_DF_D=p$ from $VF=p$.

`entry` records $a_{ij}(u,x)=((V_D^i u)(V^j x))_0$. Under both relations,
shifting $u$ by $V_D$ increments $i$, and shifting $x$ by $V$ increments
$j$. Applying $F_D$ to $u$ gives $a_{i,j+1}^p$, and applying $F$ to $x$
gives $a_{i+1,j}^p$. These last formulas follow by commuting $F$ with
$V^j$ and $F_D$ with $V_D^i$ and using the coefficient action.

`dualV_V` identifies $(V_D u)(Vx)$ with Verschiebung of $u(x)$ by applying
$\varphi$ and using $FV=p$ on both modules. Iteration gives `entry_diagonal`,
\[
 a_{i+n,j+n}(u,x)=((V_D^i u)(V^j x))_{-n}.
\]
Consequently the main diagonal recovers $u(x)$ and the arrays for all
$x$ determine $u$. If $p^n x=0$, then $a_{ij}=0$ whenever both indices are
at least $n$. The proof inducts on $n$, replacing $x$ by $FVx$ and using
injectivity of the $p$th power on $k$.

These are algebraic formulas for the coefficient side of the pairing. See
J.-M. Fontaine, *Groupes p-divisibles sur les corps locaux*, Astérisque
47–48 (1977), III §5.2, printed pp. 155–157, in particular the dual action
on p. 155 and the recovery of coefficients in Proposition 5.2. Here the
value module uses the covector convention of `PerfectFieldCovectorStatement`,
under which $\varphi$ corresponds to Frobenius on fractions modulo $W$.
The two nonnegative indices record the shifts separately. The formulas
are derived directly and do not require a finite length hypothesis or a
geometric realization. The literature ID is `fontaine-1977-groupes-p-divisibles`
and the PDF SHA-256 is `72f60fd449eb18610d105d807e7cd21b596b7035fa99ae0743b1775f266202c8`.
