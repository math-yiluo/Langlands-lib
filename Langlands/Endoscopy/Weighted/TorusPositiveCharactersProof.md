# Geometric characters detect the positive subgroup of a local torus

`torusPositiveCharacters` proves
[`TorusPositiveCharactersStatement`](TorusPositiveCharacters.md).
Let $F$ be a nonarchimedean local field of residue characteristic $p$ and
$T$ an affine torus over $F$. Set $E=F^{\mathrm{sep}}$ with the spectral
norm extending the local norm on $F$. Write $t_E$ for the image of
$t\in T(F)$ under `rationalExtend`. The criterion is

$$
 t\in\operatorname{torusPositive}(T)
 \quad\Longleftrightarrow\quad
 \lVert\chi(t_E)-1\rVert<1\quad\text{for every character of }T_E.
$$

By [definition](TorusPositive.md), the left side means that $t^{p^n}$
converges to $1$ in the rational point topology. The norm inequality on
the right is the strict inequality for `sepClosureValuation F`.

## The scalar criterion

The embedding `residueToSepClosure F` of residue fields gives the residue
field of $E$ characteristic $p$. Hence the image of $p$ in the valuation
ring reduces to zero, so $\lVert p\rVert<1$ (`small_prime`).

For $x\in E^\times$, suppose $x^{p^n}\to 1$. For some $n$ we then have
$\lVert x^{p^n}-1\rVert<1$. The ultrametric inequality gives
$\lVert x\rVert^{p^n}\leq 1$, so $x$ belongs to the valuation ring.
Reducing there gives

$$
 (\bar x-1)^{p^n}=\bar x^{p^n}-1=0.
$$

The residue field has no nonzero nilpotents. Thus $\bar x=1$, or
$\lVert x-1\rVert<1$ (`principal_of_power`). Conversely,
`Shimura.PrincipalUnits.tendsto_pow_pow` applies to the two strict bounds
on $\lVert p\rVert$ and $\lVert x-1\rVert$ and gives convergence to $1$.
The embedding $E^\times\hookrightarrow E$ lets `tendsto_principal` express
this equivalence using convergence in the unit group.

## Passing between points and characters

Scalar extension and character evaluation are continuous homomorphisms.
They take $t^{p^n}$ to $\chi(t_E)^{p^n}$, so the scalar criterion proves
necessity.

For sufficiency, the scalar criterion gives convergence to $1$ for every
character evaluated along $(t^{p^n})_E$. The torus splits over $E$.
Choose a splitting with coordinate characters $\chi_i$. For a regular
function $a$ on $T$ over $F$, `exists_continuous_of_splitCharacters`
expresses its pullback $a_E$ as a continuous function of the $\chi_i$.
Consequently the values $a_E((t^{p^n})_E)$ converge to $a_E(1)$.
By `rationalPointAlgebraHom_rationalExtend` these values and their limit
are the images of $a(t^{p^n})$ and $a(1)$ under the isometry $F\to E$.
Thus $a(t^{p^n})\to a(1)$ in $F$ for every $a$. The embedding
`isEmbedding_rationalPointEvaluation` recovers convergence in $T(F)$
from these coordinate limits. This is the argument of
`tendsto_of_characters` applied to the sequence of powers.
