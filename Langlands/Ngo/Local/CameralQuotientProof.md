# Proof of the component map on the generic cameral torus

`Langlands.Ngo.Local.cameralQuotient` proves
[`CameralQuotientStatement`](CameralQuotient.md) by specializing the
[tame quotient of fixed Weil points](TameWeilQuotientProof.md).
Write $R=K[[t]]$, $F=K((t))$, $C$ for the cameral algebra and $B$ for
its normalization in $F\otimes_R C$.

## The branch and inertia

Good characteristic gives finiteness of the Weyl group $W$ by
`weylOrderUnit`. Apply [`cameralSplitting`](CameralSplittingProof.md) to
the free toral point. The monodromy field $L/F$ is finite Galois,
restriction $\theta=\mathrm{branchGalois}\,\pi$ from inertia $I$ onto
$\operatorname{Gal}(L/F)$ is surjective, and a primitive rotation in
tame coordinates lifts to $I$.

For the given branch $r$, the branch hypothesis and injectivity of the
generic comparison give three properties of $y=\mathrm{genericBranch}\,r$.
It agrees with $r$ on $B$ after inclusion into $L$, the translates
$y\circ\rho(w)$ are distinct, and $\theta(i)\circ y=y\circ\rho(\pi(i))$,
where $\rho$ is the Weyl action on generic functions. By
`Module.finrank_baseChange` the assumed rank of $C$ over $R$ gives
$\dim_F(F\otimes_R C)=|W|$.

## The pairing and quotient

The character action $\alpha(i)$ is the action of $w=\pi(i)$ by
definition. The perfect pairing identifies a cocharacter $m$ with the
functional $e(m)$ on the character lattice. Moving the weight action of
$w$ across the pairing by `toLinearMap_weightEquiv` combines it with the
coweight action of $w^{-1}$ in $\beta(i)$. The product $w^{-1}w=1$
gives $e(\beta(i)m)(\alpha(i)x)=e(m)(x)$.

These data and the assumed invariance of $s\circ r$ under $\pi(I)$
supply the hypotheses of `tameWeilQuotient`. Its unique surjection to
$Y_I$ tests the class of $m$ by `tameRepresents` on the character
evaluated at $y$, using the valuation on all characters and the leading
coefficient on the kernel of the cyclic sum. Its pullback is along
`normalizationMap`, and its special evaluation is at $s\circ r$.
Thus the kernel consists exactly of points whose pullbacks extend to
integral fixed Weil points for $B$ with that evaluation of their reduction
in the identity component of $\operatorname{Spec} K[X_I]$.
