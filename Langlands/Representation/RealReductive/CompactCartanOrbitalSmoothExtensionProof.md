# Smooth extension of the compact Cartan orbital integral

`Langlands.RealReductive.compactCartanOrbitalSmoothExtension` proves
`CompactCartanOrbitalSmoothExtensionStatement R`. For a connected group of
inner type, let $\mathfrak t$ be a compact Cartan algebra and $\Delta$ a
positive system. Assume that the restriction of $f$ to the zero group is
Schwartz and has vanishing regular orbital integrals on every theta-stable
Cartan of positive split rank. For each Haar measure $\mu$ on the zero group,
the proof constructs a smooth function on all of $\mathfrak t$ whose value
when $\exp X$ is regular is

$$
 e^{\rho(X)}\prod_{\alpha\in\Delta}(1-e^{-\alpha(X)})
 \int_{{}^0G} f(x^{-1}\exp(X)x)\,d\mu(x).
$$

## Extension on the cover

Write $H$ for the Cartan subgroup in the zero group. It is compact by
`compactSpace_cartanSubgroup_of_isEllipticCartan`. Give it Haar probability
measure and choose a compatible measure on $H\backslash {}^0G$. The regular
vector defining $\Delta$ gives the finite positive system
`compactCartanPositiveFinset`. Apply `InnerOrbital.extension` with these data.
Every strictly larger split rank is positive, so the assumed vanishing
supplies the entire orbital hypothesis. This gives a smooth function $F$ on
the ρ-cover agreeing there with the invariant integral at regular points.

## Pullback to the algebra

The compact Cartan forces the central split Lie algebra to vanish. Consequently
the identity component lies in the zero group, and every $X\in\mathfrak t$
lifts through `cartanZeroToCartan`. Each root space has dimension one by
`finrank_cartanRootSpace_eq_one`. Thus `root_exp` evaluates the determinant
root character at $\exp X$ as $e^{\alpha(X)}$. Multiplication over the
positive roots shows that $e(X)=(\exp X,e^{\rho(X)})$ lies on the cover.

The desired extension is $F\circ e$. In `smooth_lift`, choose a linear right
inverse $s$ of `cartanZeroToCartan`. At each $X$ the smoothness condition for
$F$ at $e(X)$ gives a smooth germ at zero in the cover's exponential
coordinates. Compose it with $Z\mapsto s(Z-X)$. Commutativity in the Cartan
algebra and additivity of the half sum identify the resulting coordinates
with $e(Z)$. Therefore the composition is smooth at $X$, including when
$\exp X$ is singular.

## The regular formula

When $\exp X$ is regular, `cartanRootCharacter_ne_one_at_regular` puts $e(X)$
in the regular set of the cover. The real-root sign is one on an elliptic
Cartan. The lemma `denominator_eq` identifies the two half sums and uses
`root_exp` to evaluate each inverse character in the denominator.
Finally $H$ centralizes $\exp X$ since its adjoint action fixes $X$. The
constant function one is a normalizing function for Haar probability on $H$.
Applying `IsCompatible.integral_descend_eq` to the continuous orbit integrand
therefore gives the full Haar integral with no extra volume factor.
