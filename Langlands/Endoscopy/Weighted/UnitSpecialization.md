# Specialization to a Levi center for the weighted unit

Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, II.4.1 (1), p. 301, use descent for the weighted integral of the
hyperspecial unit. `UnitSpecializationStatement` gives a conditional
reduction of this identity to descent in general position, local tests
and defining deformation limits. It adapts the two limits in the proof
of the **invariant** lemma of II.1.7, pp. 199–203. Here local tests for
the weighted unit come from `LeviSlices.AtClass` at equisingular points.
No invariant-to-weighted identification is assumed.

## The two centers

`positions F S` excludes the equations $\alpha(a)=1$ for $\alpha\in S$.
`SpecializeLimitStatement` says this set is dense if constants separate
from positive logarithmic germs. Indeed separation precludes an empty
generic neighborhood at one. Near an arbitrary point only roots taking
value one there need to be moved off one by a small translation. Given
a continuous homomorphism $t$ from a second split torus, suppose that for
generic $b$ near one the value $g(b)$ agrees with $f(a)$ for all generic
$a$ sufficiently close to $t(b)$. Then a limit of $f$ along the first
generic locus at one is also a limit of $g$ along the second. The size
of the neighborhood of $t(b)$ may depend on $b$.

`BasisLocallyConstantStatement` uses nonvanishing of the differences
$\alpha(x)-\alpha(x)^{-1}$ to get local constancy of `BasisSum.value`.
`SlicedValueStatement` concerns a family of distributions in a moving
fiber. `SlicedFamily` assumes continuity of the class map at the point,
local constancy there on each fixed test, and the equisingular slice
criterion there. The value of the weighted unit is then locally constant
by the single test furnished by `EquisingularTestStatement`.

## Descent on the span

Fix the starting Levi $M$, an ambient $H$ and $M\subsetneq L\subseteq H$.
`FlatData` realizes the diagram by a finite join semilattice with bottom,
Euclidean flats taking joins to intersections, and the determinants of
`LeviSpaces`. It identifies terms with the whole interval above $M$ up
to each ambient index, excluding $M$. Partners correspond exactly to
nonzero determinants. Write $J_R^H$ for the form `J R H` evaluated at
the unit, in the Haar coordinates of `Ordinary.r`. On the bottom and
proper rows these forms agree with the ones used in `WeightedDescent`.

For a generator $\gamma$, put $c_M(a)=1$ and use `BasisSum.value` for
$c_B(a)$ when $B\ne M$. With $\gamma_a$ the shifted generator, the
partial sum in the statement is

$$
 \Phi(a)=\sum_{R\le H} \Big(\sum_B d_M^R(L,B)c_B(a)\Big)
           J_R^H((\gamma_a)^R).
$$

`InducedDescentStatement` uses the defining limits of `W.deformation`
for the starting Levi and the following hypotheses of `Specializes`.

1. For generic $a$ near one, the rows with $d_M^R(L,B)\ne0$ satisfy
   equisingular descent from $R$ to $B$ at $\gamma_a$ with coefficients
   $d_B^H(R,T)$. All forms in this formula use unit tests.
2. `InducedFamily` gives a second center, its map $t$, separation there,
   commutation of translated induction with induction through $L$, and
   a decomposition $\gamma^L=\sum_i k_i\eta_i$. For generic $b$ near
   one the slice and root conditions above hold at $t(b)$ on the
   contributing terms.
3. On each $\eta_i$ the deformation based at $L$ has limit $J_L^H(\eta_i)$
   with coefficients $\sum_B d_M^R(L,B)c_B(t(b))$ for $L\le R\le H$.
   This includes the input identifying the restricted coefficients with
   the ones for induced orbits, corresponding to II.1.7 (9)–(11).

Regrouping by `DescentSumStatement` gives the generic limit
$\sum_T d_M^H(L,T)J_M^T(\gamma)$ of $\Phi$. Local constancy at $t(b)$
allows specialization to the second center. Linearity on the induced
decomposition gives the second limit $J_L^H(\gamma^L)$. Uniqueness of
the limit there therefore identifies the two values. The statement gives
both the generic limit of $\Phi$ on the first center with this value and
`W.Descends` on the full span. It supplies no general-position descent
formula or construction of induced orbits.
