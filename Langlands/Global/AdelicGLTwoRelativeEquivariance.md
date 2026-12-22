# The Borel of $\mathrm{GL}_2/\mathbb Q$ in the relative spectral transform

`GLTwoRelativeEquivarianceStatement` specializes the
[relative transform and its equivariance](AdelicRelativeSpectralEquivariance.md)
to the upper Borel `b.X` of a [measured pair of Borels](../TraceFormula/TwistedDiscrete/ProperLevi/GLTwoBorels.md)
`b : GLTwoBorels`. The lower Borel `b.Y` is the exchanged model. It asserts that such
pairs exist and that every pair has the following three properties.

## The Weyl reflection

Write $w$ for the rational permutation matrix `GLTwo.w` and $c$ for `reflection b`, the
inverse of the Levi isomorphism of the ordinary exchange `b.ordinary`. `IsReflection b`
says that $(w,c)$ is a self-conjugation of the upper Borel in the sense of
`IsWeylConjugation`. The relative parameter space $(\mathfrak a_M^G)^*$ of the upper
Borel, `relativeParameterSpace`, has dimension one. The real parameter map
$\nu\mapsto w\nu$ of $(w,c)$ acts on it by $-1$.

`HasReflectionIndex b` concerns an arbitrary `RelativeSpectralData` for the family with
the single member `b.X`. Its relative coordinate has dimension `m = 1`. Its Weyl index
set `T` has exactly two elements, with coordinate maps $x\mapsto x$ and $x\mapsto -x$.
The statement does not assert that such data exist.

## The exchanged Borel model after transport

`IsTransportCompatible b` quantifies over all
[imaginary actions](AdelicImaginaryInducedAction.md) $I_X$ on $H_X$ and $I_Y$ on $H_Y$.
It asserts a unitary operator $L:H_X\to H_Y$ such that, for every continuous section
$v$ representing $h$ (`IsSection`), the function $g\mapsto v(w^{-1}g)$ is a continuous
section representing $Lh$. Such an operator is unique, since sections span a dense
subspace. For every real parameter $\nu$ of the upper Borel and every adelic point $y$,

$$
 L\,I_X(i\nu,y)=I_Y(i\,w\nu,y)\,L ,
$$

where $w\nu$ is `realWeylParameter b.X.l c b.Y.π ν`, the parameter of the lower Borel
obtained by composing characters of the upper Borel with the map that sends a point of the
lower Borel to its diagonal Levi component and then applies $c(m)=w^{-1}mw$. Finally, at the origin every
operator $I:H_Y\to H_X$ that is standard at zero (`IsStandardAtZero`) satisfies
$I\,I_Y(0,y)=I_X(0,y)\,I$. By [the statement on imaginary actions](AdelicImaginaryInducedAction.md),
these actions at zero are the right actions of the proper-Levi theory.

## Sources

J. Arthur, *An introduction to the trace formula*, §7, in
`arthur-ellwood-kottwitz-2005-harmonic-analysis-shimura`. On p. 33 (PDF p. 45) the Weyl
sets of $\mathrm{GL}(n)$ are given by permutations of blocks. On p. 34 (PDF p. 46),
formula (7.2) defines
$(M(s,\lambda)\varphi)(x)=\int\varphi(w_s^{-1}nx)\cdots dn$ and states formally that
$M(s,\lambda)$ intertwines $I_P(\lambda)$ with $I_{P'}(s\lambda)$. For the Borel of
$\mathrm{GL}_2$ the left translation $\varphi\mapsto\varphi(w^{-1}\cdot)$ is the first
factor of this formula, taking the upper Borel model to the lower one. The operator $L$
is its completed form, and the intertwining identity above is the corresponding exact
statement for that factor. The two Borels and the exchanges follow Mœglin and
Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2, X.5.1,
pp. 1204–1205 (PDF pp. 643–644), `moeglin-waldspurger-2016-twisted-stabilization-2`,
as in `GLTwoBorels`. The precise form of the three predicates is derived for the
Library model.
