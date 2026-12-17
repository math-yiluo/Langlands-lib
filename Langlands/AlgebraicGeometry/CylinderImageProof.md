# Detecting a cylinder image by its rational jets

`Langlands.AffineJet.cylinderImage` proves `CylinderImageStatement` from
[`ArcImage`](ArcImage.md). Write $T=f(S)$ for the image on arcs and
$W=f_N(Z)$ for the image on points of the jet scheme.

The constant Jacobian order $e$ gives the bound required by `imageAdmissible`.
Since $2e<N$, the source level $M=N-e$ satisfies $M+e=N$. Hence $T$ is
admissible at level $N$. By `cylinderFibres`, finiteness of each exact fibre
in $S$ gives a finite union of affine $e$-planes in each rational jet fibre
in $Z$. The locus $Z$ is locally closed by `Realizes` and irreducible by
hypothesis. Thus `jetImageCodimension` gives constructibility and
irreducibility of $W$ and the formula
\[
  \operatorname{codim} W = \operatorname{codim} Z + e.
\]

To test membership of an arc $y$ in $T$, apply `jetImagePoints` over the
algebraically closed field $k$ with the identity coefficient map. The point
of $\operatorname{truncate}_N(y)$ lies in $W$ precisely when there is a
rational jet $z$ whose point lies in $Z$ and whose image is
$\operatorname{truncate}_N(y)$.

* If $y=f(x)$ for $x\in S$, take $z=\operatorname{truncate}_N(x)$.
  `Realizes` gives the point condition and `polynomialTruncation` gives
  the image equation.
* Conversely, extend $z$ by zero to $x=\mathrm{lift}(z)$. By `truncate_lift`
  and `Realizes`, $x\in S$. Now `polynomialTruncation` shows that $f(x)$
  and $y$ have the same $N$-jet. Since $f(x)\in T$, admissibility of $T$
  gives $y\in T$.
