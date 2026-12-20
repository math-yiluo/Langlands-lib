# The Levi commutator as a change of variables

`Langlands.Endoscopy.Weighted.Unramified.radicalChangeStatement` proves
[`RadicalChangeStatement`](RadicalChange.md). Take a smooth affine group
$G$ over a nonarchimedean local field $F$ of characteristic zero and an
$F$-cocharacter $\chi$. Write $U$ for the subgroup contracted to the identity
by $\chi$ and $z$ for a rational point centralizing $\chi$. Set $g=z^{-1}$
and $\alpha(x)=gxg^{-1}$. The order of factors in
$$
c_z(x)=\alpha(x)^{-1}x=z^{-1}x^{-1}zx
$$
gives $x^{-1}zx=z c_z(x)$. For the endomorphism $A=1-\operatorname{Ad}(g)$
on `radicalSpace`, the hypothesis $\det A\ne 0$ implies that $c_z$ is
bijective on $U(F)$ and carries every Haar measure $du$ to
$|\det A|_F^{-1}du$.

## The determinant and the filtration

The proof uses the rational weight filtration over $F$. By representability
of the centralizer, $g$ lifts to a point $m$ of its representing scheme.
Let $L$ be the differential on $\operatorname{Lie}(U)$ of conjugation by $m$.
For the inclusion $i$ of the represented radical, `differential_inclusion`
shows that
$$
di(Lv)=\operatorname{Ad}(g)\,di(v).
$$
Indeed the identity `centralizerAdjointAction_act_comp` on dual numbers
computes the action by conjugation. The constant lift of $m$ followed by
the centralizer inclusion is the same constant point used in the definition
of the rational adjoint action. Since $i$ is a monomorphism,
`Lie.targetMapLinear_injective` identifies $\operatorname{Lie}(U)$ with
its image `radicalSpace`. Thus $A$ is conjugate to $1-L$ and
`displacement_det_eq` gives $\det(1-L)=\det A$.

With this nonzero determinant,
[`exists_displacementVectorFiltration_of_smooth`](../../Representation/Aubert/General/DynamicUnipotentDisplacementHaar.md)
gives a finite descending sequence $U(F)=U_0\supseteq\cdots\supseteq U_N=1$
stable under $\alpha$, continuous open surjective homomorphisms
$q_r:U_r\to F^{n_r}$ with kernel $U_{r+1}$, and linear automorphisms $D_r$
satisfying
$$
D_r q_r(y)=q_r(y)-q_r(\alpha(y)),\qquad
\prod_{r<N}\det D_r=\det A.
$$
The $D_r$ come from the diagonal weight blocks of $1-L$ in homogeneous
coordinates. Smoothness and affineness suffice for this construction.

## Solving the equation

`bijective_displacement_of_filtration` uses the same vector quotients for
both directions. If $c_z(x)=c_z(y)$, then $w=xy^{-1}$ is fixed by
$\alpha$. Whenever $w\in U_r$, we have $D_r q_r(w)=0$. Injectivity of $D_r$
puts $w$ in $U_{r+1}$, so $w=1$ at the last step.

For a target $t\in U(F)$, the equation $c_z(x)=t$ is equivalent to
$e(x)=1$ for $e(x)=\alpha(x)t x^{-1}$. Start with $x=1$. Given
$e(x)\in U_r$, choose $y\in U_r$ with $q_r(y)=D_r^{-1}q_r(e(x))$. Then
$$
e(yx)=\alpha(y)e(x)y^{-1},\qquad
q_r(e(yx))=q_r(e(x))-D_r q_r(y)=0.
$$
This puts the new error in $U_{r+1}$. After $N$ steps the solution is exact.

## The Haar factor

The rational point group is locally compact, Hausdorff and second countable.
`DynamicUnipotentContainment.isClosed_unipotentPoints` gives closedness of
$U(F)$, and `DynamicUnipotentContainment.exists_compactOpenSubgroup` applied
to singletons covers it by compact open subgroups. With the induced Borel
structure, `displacement_of_filtration` applies
[`map_twistedConjugationMap_of_vectorFiltration`](../../Analysis/Local/TwistedConjugationFiltration.md).
It yields the product of the inverse additive Haar characters of the
$\det D_r$. Multiplicativity combines them into the inverse character of
$\det A$. Finally `distribHaarChar_eq_residueNormalizedAbsoluteValue` converts
this scalar to $|\det A|_F^{-1}$, embedded by `ENNReal.ofReal`. The measure
on both sides is the same $du$, so there is no choice of relative normalization.
