# Inverting the radical substitution in the orbit chart

The substitution of Arthur, *The local behaviour of weighted orbital
integrals*, §3, (3.1)–(3.3) and (3.8), pp. 236–239, and §6, (6.1)–(6.2),
pp. 250–251, puts the old radical variable into the vector whose norm
contributes to the modified weight. `RaoInverseStatement` gives a coordinate
form of this step for the unipotent terms of Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1, II.1.5, pp. 194–195.
The bound by a single algebra of functions is a consequence of the
filtration and the specified action of the split center.

## Parameters and conclusion

Use a [radical orbit](RadicalTerms.md) $R$ in a smooth affine group $G$
over a characteristic-zero nonarchimedean local field $F$, with topological
group of rational points. Let $N$ be the radical and let
$E:F^n\to N$ satisfy [the filtered exponential conditions](RaoRadical.md).
Assume the set `positions F S` of parameters avoiding the given walls is dense.
For another smooth affine group $G_0$, take an injective linear map $i$ from
$F^α$ into the positive weights of a cocharacter of $G_0$ and an exponential
$E_0(x)$ with the specified Lie series at $i(x)$. A morphism $k:G_0\to G$
sends $E_0(x)$ to a point $ζ(x)$ in the Levi. Require `R.Compatible` at
every $ζ(x)$, including points outside the unipotent orbit domain.

For any finite auxiliary block $F^β$ there is a vector $y(b,x,u,w)$ in
$F^n$ with entries in [the wall algebra](WallPolynomial.md) for the root
list of $R$. For every $b$ in `positions F S`, all $x,u$ and $n_0\in N$,
put $g=a(b)ζ(x)$. Then
\[
 E\big(y(b,x,u,E^{-1}(g^{-1}n_0^{-1}g n_0))\big)=n_0.
\]
The last three inputs of $y$ form one coordinate vector by concatenation.
An `AlgebraicVector` is a function $r(g)=f(ρ(g)v)$ for an algebraic matrix
representation, a fixed vector and a linear map. For any finite list $r_ω$
with common finite output index, the vectors $r_ω(E(y)^{-1})$ are triangular
outputs on `positions F S` with a common integration degree. They are
continuous in the integration variables for every fixed $b$.

## Denominator calculation

In the radical basis the inverse action of $g$ is $A=U_x T_b$, where $T_b$
is diagonal with entries $b^{\gamma_j}$ and $U_x$ is unipotent and commutes
with $T_b$. The entries of $U_x$ are polynomial in $x$ by applying the
[positive-weight exponential](RaoExponential.md) to the adjoint representation
restricted along $k$ at $-x$ and taking coordinates on the invariant subspace.
The [determinant identity](RadicalNormalization.md) gives on the generic set
\[
 \det(1-A)=\det(1-T_b)=(-1)^n\prod_j(b^{\gamma_j}-1).
\]
Each root belongs up to sign to $S$, so these factors are nonzero there.
Density excludes a zero character. In exponential coordinates the
commutator has the form $p(-Av,v)$ for the polynomial product $p$. The
filtered multiplication congruence with increments $-As,s$ gives the linear
part $1-A$. The [uniform inverse formula](FilteredInverse.md) thus uses
only entries of $A$, the signed reciprocal product and $w$. Substituting
these functions defines $y$ everywhere, with the recovery identity required
only off the walls. Finally $E(y)^{-1}=E(-y)$ has polynomial entries in
$y$ in every algebraic representation by the positive-weight exponential
on the full radical. The finite family criterion in `WallPolynomialStatement`
gives the degree and continuity conclusions.
