# Reduced strata of constant cameral defect

Ngô, *Le lemme fondamental pour les algèbres de Lie*, §§5.6.1–2 and
5.6.5–6 (pp. 100–101), groups the pointed normalization strata by their
common value of $\delta$. Each level is open in the closed union for the
corresponding lower bound on $\delta$. The same construction restricts to
the pointed anisotropic open.

`CameralDeltaLociStatement` formulates this construction on the generically
regular parameter scheme $U$ and along every map $r:B\to U$. In particular
one can take the identity, `forgetToRegular`, or the composite with the
inclusion of the pointed anisotropic open. In the last case the level set
is `pointedAnisotropicDeltaStratum` for that composite.

## Geometry and coefficients

The curve is smooth of relative dimension one, geometrically connected
and projective over a field. A finite type parameter scheme carries a
family of characteristics. The toral map is finite, flat and surjective,
étale over the specified open, and invariant under a finite étale group
scheme action. We use `DeckSections` for a finite étale surjection $P$
over the curve and a semidirect product $W\rtimes D$ of finite groups.
The order of $W$ is invertible in the field and $D$ acts freely on the
geometric points of $P$. These hypotheses allow the order of $D$ to be
divisible by the characteristic.

The geometric invariant `cameralDelta` uses the split cover and a finite
free integral lattice with action $\kappa$. It is the invariant dimension
of the normalization quotient with coefficients in the dual of the
scalar-extended lattice. The character lattice gives the expression in
Corollary 4.9.4 (p. 70). The conclusion includes invariance under extending
algebraically closed fields. We use `deltaAtPoint` to write the resulting
function on all scheme points as $\delta$.

## Levels and labels

`HasDeltaLoci B (fun b => δ (r b))` requires finite image. For every
$m\in\mathbb N$ it requires a closed set where $\delta\circ r\ge m$
and a locally closed set where $\delta\circ r=m$. The first is realized
by a reduced closed subscheme $Z$ of $B$, the second by an open $V$ of $Z$.
For a quasi-compact morphism $g:T\to B$ from a reduced scheme, having
value $m$ everywhere is equivalent to factoring uniquely through $V$.
These are reduced structures on each base separately. The claim about
arbitrary pullbacks concerns the values at points and allows reduction
after base change.

For a universal cameral normalization over $N\to U$, every radicial
stratification of $N\times_U B\to B$ has an antitone function on its
indices whose value at the label of $b$ is $\delta(r(b))$. Thus specializing
along the frontier order can only increase the defect. This assertion
concerns any such stratification when given. The existence of the level
loci has no stratification hypothesis.

The generalization uses constancy of the geometric defect along families
of simultaneous normalizations and specialization of the invariant
normalization quotient. It avoids a choice of mark on the original curve.
The degree condition in Lemma 5.6.4 concerns vanishing on the greatest
stratum, a separate assertion. The comparison with the affine dimension
of the Picard group in §5.6.6 is also separate.
