# From a single test at zero to all orbital integrals on a Cartan

`OrbitalDilation.orbitalDilation` proves `OrbitalDilationStatement` from
`OrbitalOriginBound`. This is a reduction. The bound for a single neighbourhood
test near zero is its hypothesis.

Fix a connected reductive group over the given characteristic-zero
nonarchimedean local field, a kernel with coherent measures, and a regular
semisimple $X$. Write $T=G_X(F)$ and $\mathfrak t=\ker(\operatorname{ad}X)$.
Assume $|J(Y,\mathbf 1_V)|\le c$ for regular $Y$ near zero in a neighbourhood
$U$ with $G_Y(F)=T$, where $V$ is a compact clopen neighbourhood of zero.
We seek a bound for a fixed Schwartz–Bruhat function $f$ on all regular $Y$
with this centralizer.

## Dilation of a regular element

For $a\in F^\times$, the full centralizer of $aY$ as a subgroup functor
is the centralizer of $Y$. Indeed, on every affine refinement the adjoint
equation fixes the image of $aY$ exactly when it fixes the image of $Y$.
Scalar extension takes $a$ to a unit, so linearity gives cancellation.
`centralizer_smul` proves this equality, and `torus_smul` proves the
corresponding equality for rational stabilizers directly.

For an endomorphism $A$, the identity induces an isomorphism between the
quotients by the kernels of $A$ and $aA$. Under this isomorphism the induced
endomorphism for $aA$ is $a$ times that for $A$. Taking determinants gives
`det_smul`, the quotient argument of `Tempered.DiscriminantRayProof` applied
here in arbitrary universes. With $A=\operatorname{ad}Y$ this yields

$$
D(aY)=a^{d_Y}D(Y),\qquad
 d_Y=\dim_F(\mathfrak g/\ker(\operatorname{ad}Y)).
$$

Thus $aY$ is again regular semisimple. For the specified $Y$,
`WeylCartanFacts.cartan_eq_iff_torus_eq` gives
$\ker(\operatorname{ad}Y)=\mathfrak t$. In particular $Y\in\mathfrak t$
and $d_Y=d=\dim_F(\mathfrak g/\mathfrak t)$ is independent of $Y$.

## Comparison of integrals

Suppose $M\ge 0$ and $|f(Z)|\le M\operatorname{Re}\varphi(aZ)$ everywhere
for a test $\varphi$. The measure at $Y$ is the pushforward of the measure
at $aY$ along the identity on coset representatives by `Kernel.measures_congr_ν`.
The test $Z\mapsto f(a^{-1}Z)$ on the orbit of $aY$ now gives the same
unnormalized integral as $f$ on the orbit of $Y$, since conjugation is linear.
`norm_orbital_le` uses `Kernel.converges` for $\varphi$ and the integral norm
inequality with majorant $M\operatorname{Re}\varphi$. The integral of this
majorant is at most $M$ times the norm of the integral of $\varphi$.
With the discriminant formula, `norm_J_dilate_le` gives

$$
  |J(Y,f)|\sqrt{|a|^{d_Y}}\le M|J(aY,\varphi)|.
$$

## One scalar for two compact sets

`Kernel.J_cartan_hasCompactSupport` applied to `CartanProper.cartanProperness`
gives a compact set $K$ in the ambient Lie algebra by including the topological
support of $J(\cdot,f)|_{\mathfrak t}$. By joint continuity of multiplication
by scalars, every sufficiently small scalar contracts a given compact set
into any prescribed neighbourhood of zero (`eventually_contract`). The
punctured neighbourhood filter is nontrivial, so choose a single nonzero $a$
satisfying both $aK\subseteq U$ and $a\operatorname{tsupp}(f)\subseteq V$.

Choose an upper bound $M$ for $|f|$. The second inclusion gives the comparison
with $\varphi=\mathbf 1_V$. When $J(Y,f)\ne0$, the first inclusion allows us
to apply the assumed bound at $aY$. Since $r=\sqrt{|a|^d}>0$, the constant
$\max(1,Mc/r)$ works for all the indicated $Y$, including points where
$J(Y,f)=0$. This proves `bound_of_origin` for the fixed data and hence
the asserted implication.
