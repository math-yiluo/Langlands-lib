# Comparing the fibres of two logarithmic maps

For the normalized source over a nonarchimedean local field $F$ of
characteristic zero, write $L$ for `twistedLog M.α` and $H$ for
`projectedHeight M.G V.project`. The theorem `Twisted.twistedLattice`
identifies the two images by the rule $L(x)\mapsto H(x)$.

First apply the hypothesis `ProjectedLatticeStatement` with the
projection and pairing from the given `LeviTorus` data $V$. The torus
lemmas `pair_separates`, `pair_project` and `realizesPairing` supply
the separation, projection and cocharacter pairing identities. This
gives both discreteness of the image of $H$ and `Spectral.FullLattice`,
which says this image is the integral span of a real basis of the
subtorus space.

To compare fibres, `fixed_of_points` first upgrades invariance of a
character on rational points to equality with its algebraic pullback.
The character and its pullback have the same evaluations by the
restriction formula. Injectivity of `Gm.affinePointsEquiv` converts
this into equality of their composites with every rational point.
The source is reduced by smoothness, and its rational points are
Zariski dense by `ReductiveRationalPointDensityStatement` since $F$
is infinite and the source group is connected reductive. The target
$\mathbf G_m$ is separated. Thus `hom_ext_of_denseRationalPoints`
gives equality of the morphisms. In the reverse direction it suffices
to evaluate the algebraic equality at each point.

For a pointwise invariant character $\chi$, `pair_project` gives
$$
  \langle\chi,H(x)\rangle = L(x)(\chi),
$$
where the right side uses the algebraic invariance just proved.
Since the pairing separates, $L(x)=L(y)$ implies $H(x)=H(y)$.
Conversely, if $H(x)=H(y)$, view each algebraically fixed character as
pointwise invariant and apply the same identity to get $L(x)=L(y)$.

The lemma `rangeEquiv` chooses a representative for each value of the
first additive map and applies the second map to it. Coincidence of the
fibres makes this independent of the representative and injective.
Additivity and surjectivity follow on representatives. The resulting
additive equivalence satisfies the required pointwise formula for
`twistedHeight` because the chosen origin is zero.
