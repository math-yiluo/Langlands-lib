# Hilbert 90 for geometric points of $\mathrm{SL}_2$: proof

`hilbert90` proves `Hilbert90Statement` from
`Langlands.Stabilization.Geometric.Descent.SL2Pair.Frame`. Let $k$ be a field
of characteristic zero, $\bar k$ its algebraic closure (`AlgebraicClosure k`),
and $c$ a locally constant map from the absolute Galois group of $k$ to the
$\bar k$-points of `factor k`, the special linear group scheme
`SpecialLinear.groupScheme (Fin 2)`, with
\[
 c(\sigma\tau)=c(\sigma)\,\sigma(c(\tau)).
\]
The proof produces $g\in\mathrm{SL}_2(\bar k)$ with $g\,c(\sigma)=\sigma(g)$,
that is $c(\sigma)=g^{-1}\sigma(g)$, for every $\sigma$. In Serre's terms this is
the triviality of $H^1(\bar k/k,\mathrm{SL}_2)$, with the convention of
*Galois Cohomology*, Chapter I, §5.1, p. 45, that $a$ and $b^{-1}a_s\,s(b)$
are cohomologous. Since $\mathrm{SL}_2=\mathrm{Sp}_2$, it is a case of
Chapter III, §1.2, Proposition 3, p. 123. The proof below instead deduces it
from Hilbert 90 for $\mathrm{GL}_2$ (Chapter III, §1.1, Lemma 1, p. 122) by
normalizing the determinant.

## From scheme points to matrices

`SpecialLinear.affinePointsEquiv` identifies the points
`barSpec k ⟶ (factor k).X` with $\mathrm{SL}_2(\bar k)$ as groups. Since
`galArrow σ` is the spectrum of $\sigma$, `Corepresented.affinePointsEquiv_naturality`
shows that precomposition with `galArrow σ` becomes $\sigma$ applied to every
entry. Write $M(\sigma)$ for the matrix of $c(\sigma)$. The cocycle law at
$\sigma=\tau=1$, with `GaloisCocycle.arrow_one`, gives $c(1)=c(1)c(1)$, so
$c(1)=1$ and $M(1)=1$. The map $M$ is locally constant, being $c$ followed by
a map, and satisfies $M(\sigma\tau)=M(\sigma)\,\sigma(M(\tau))$ as a matrix
identity.

## Trivializing in $\mathrm{GL}_2$

Characteristic zero makes $\bar k/k$ Galois (Mathlib's `IsAlgClosure.isGalois`).
`GaloisVectorDescent.exists_matrix_coboundary_of_isLocallyConstant` from
`Langlands.LinearAlgebra.GaloisVectorDescentInfinite` therefore gives an
invertible $P$ with
\[
 M(\sigma)\,\sigma(P)=P\qquad\text{for all }\sigma.
\]
That module finds a finite Galois subextension whose fixing subgroup lies in
the fibre of $1$, uses the cocycle law and normality to descend $M$ to its
finite Galois group, and applies `GaloisVectorDescent.exists_matrix_coboundary`.

## Determinant one

`exists_sl_mul_map_eq` is a statement about any field $K$ and any family of
ring endomorphisms $f_i$ of $K$: if $\det M_i=1$ and
$M_i\,f_i(P)=P$ with $P$ invertible, then there is $Q$ of determinant one
with $M_i\,f_i(Q)=Q$. Indeed, with $d=\det P\neq 0$, taking determinants
gives $f_i(d)=d$. The diagonal matrix $D=\mathrm{diag}(d^{-1},1)$ is
therefore fixed by every $f_i$, and $Q=PD$ has determinant $1$ and satisfies
\[
 M_i\,f_i(Q)=M_i\,f_i(P)\,D=PD=Q .
\]
It is applied with the family of all $\sigma\in\mathrm{Gal}(\bar k/k)$ and the
matrices $M(\sigma)$.

## The requested convention

Put $g=Q^{-1}\in\mathrm{SL}_2(\bar k)$. From $M(\sigma)\,\sigma(Q)=Q$,
\[
 g\,M(\sigma)=Q^{-1}M(\sigma)=\sigma(Q)^{-1}=\sigma(g).
\]
The required point is the inverse image of $g$ under
`SpecialLinear.affinePointsEquiv`. The identity
$g\,c(\sigma)=$ `galArrow σ ≫ g` follows by injectivity of that comparison,
since it is multiplicative and natural.
