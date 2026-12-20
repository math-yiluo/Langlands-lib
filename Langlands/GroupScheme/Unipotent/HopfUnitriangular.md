# Unitriangular equations from matrix coefficients of a bialgebra

Let $C$ be a commutative bialgebra over a field $F$. `UnitriangularCoefficients F C n` is an
$n\times n$ matrix $M$ with entries in $C$ such that

* $\Delta M_{ij}=\sum_l M_{il}\otimes M_{lj}$ and $\varepsilon(M_{ij})=\delta_{ij}$,
* the entries $M_{ij}$ generate $C$ as an $F$-algebra,
* $M_{ii}=1$ and $M_{ij}=0$ for $j<i$.

For a unipotent group of finite type such a matrix exists by
`Algebra.GradedHopf.exists_unitriangular_matrixCoefficients`.

## The equations

`equations` is the family of unitriangular equations (`UnitriangularEquations F n`) whose
ideal is the kernel of $F[x_{ij}]\to C$, $x_{ij}\mapsto M_{ij}$ (surjective,
`matEval_surjective`). Its solutions over a commutative $F$-algebra $R$ are exactly the
matrices $(\chi(M_{ij}))$ for $F$-algebra maps $\chi:C\to R$ (`mem_points_iff`): a matrix
annihilated by the kernel defines an algebra map on $F[x_{ij}]/\ker\cong C$
(`exists_algHom`). The required properties hold because:

* $x_{ii}-1$ and $x_{ij}$ ($j<i$) lie in the kernel by the unitriangularity of $M$;
* the identity matrix is $(\varepsilon(M_{ij}))$ (`map_counit`);
* the product of the solutions given by $\chi$ and $\psi$ is the solution given by the
  convolution $\chi*\psi=m\circ(\chi\otimes\psi)\circ\Delta$ (`conv`, `map_conv`), by the
  comultiplication formula.

## Endomorphisms

For an $F$-algebra endomorphism $\sigma$ of $C$, `endoPoly σ` chooses polynomials
$P_{ij}$ with $P_{ij}(M)=\sigma(M_{ij})$. They act on solutions by
$(\chi(M_{ij}))\mapsto(\chi(\sigma M_{ij}))$ (`polyMap_endoPoly`). If $\sigma$ is a
bialgebra endomorphism, this action is multiplicative, because $\sigma$ commutes with the
comultiplication; `polyEndo σ` is the resulting `PolyEndo` of the equations, and
`polyMap_polyEndo` records its action.
