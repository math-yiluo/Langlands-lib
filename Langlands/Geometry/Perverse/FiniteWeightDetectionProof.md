# Detecting weights by finite direct image

The theorem `finiteWeightDetection` proves `FiniteWeightDetectionStatement`.
Let $f:X\to Y$ be a morphism over the finite field $k$ as in that statement.
For the pullback assertion, $f$ can be arbitrary. Pullback is exact and
preserves punctual purity, so `pullWeilBound` can pull back a finite
filtration of a sheaf while retaining the upper bound on the weights of
its quotients. In `pullComplexBound`, `upperStarToComplexIso` identifies
pullback on sheaves in degree zero with pullback on the corresponding
complexes. The lemma `WeilComplex.IsMixedOfWeightsAtMost.map_of_forall_toComplex`
then gives the same conclusion for bounded complexes by truncation.

## Detecting the zero sheaf

Now suppose $f$ is finite. The lemma `zeroOfFinitePush` proves that
$f_*F=0$ implies $F=0$. If $F$ were nonzero, there would be a closed point
$x$ with nonzero stalk. Frobenius $\Phi_x$ on this stalk is invertible,
so it has a nonzero eigenvalue $\gamma$ over $\overline{\mathbf Q}_\ell$.
Put $y=f(x)$. Since $\deg y$ divides $\deg x$ and both are positive,
$e=\deg x/\deg y$ is a positive integer. Choose $\beta$ with $\beta^e=\gamma$.

By `WeilSheaf.exists_charpolyRev_stalk_higherLowerShriek_zero`, the local
Frobenius polynomial of $R^0f_!F$ at $y$ is a product over the fibre. Its
factor indexed by $x$ vanishes at $T=\beta^{-1}$ because
$$
\det(1-\beta^{-e}\Phi_x)=\det(1-\gamma^{-1}\Phi_x)=0.
$$
Thus the whole polynomial vanishes there, giving a nonzero eigenvector
on the stalk at $y$. Proper comparison identifies $R^0f_!F$ with $f_*F$,
contradicting the vanishing of this direct image.

## From the counit to the weight bound

For every Weil sheaf $G$, the adjunction triangle identity gives a section
of $f_*\varepsilon_G$ via the unit at $f_*G$, where
$\varepsilon_G:f^*f_*G\to G$ is the counit. The target $Y$ is locally
noetherian, so the finite map $f$ is locally of finite presentation.
Finite direct image on pro-étale Weil sheaves is therefore exact by
`WeilConjectures.WeilSheaf.FiniteLowerStar`. Preservation of cokernels
passes to the constructible subcategories. Consequently
$f_*(\operatorname{coker}\varepsilon_G)\simeq
\operatorname{coker}(f_*\varepsilon_G)=0$. By `zeroOfFinitePush` the
cokernel itself vanishes, proving `finiteCounitEpi`.

Suppose $Rf_*K$ has upper bound $w$. In each ordinary cohomological degree
$b$, put $G=H^bK$. Exactness identifies $H^b(Rf_*K)$ with $f_*G$, so
$f_*G$ has bound $w+b$. Pulling back gives that bound on $f^*f_*G$,
and `of_epi` passes it to $G$ along $\varepsilon_G$. This proves
reflection in `detectFiniteBound`. The converse is
`WeilComplex.IsMixedOfWeightsAtMost.derivedLowerStar_of_isFinite` in
`DeligneLaumon.Reduction.FormalSteps`. Finally `detectMixedFinite` takes
the existential quantifier over the same real $w$ on both sides.
