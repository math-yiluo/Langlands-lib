# Finite localization of the distinguished rigid class

`finiteLocalComparison` proves `FiniteLocalComparisonStatement`. This is
the comparison of finite projections in the proof of Corollary 3.3.8 of
T. Kaletha, *Global rigid inner forms and multiplicities of discrete
automorphic representations* (2018), §3.3,
`kaletha-global-rigid-inner-forms-2018`. The argument works directly with
cochains. It constructs the continuous cochain required at a single
admissible index and any place $v$.

## Comparison for the finite cup

Take a fundamental Tate cocycle $T$, a reference place above $S$ and a
section datum for the canonical local class. By `localUnit_cocycle` and
`localUnit_inv` the cocycle read at the chosen lift has invariant
$1/|D_v|$ for the finite local quotient $D_v$. Consequently
`exists_isLevelSplitting_pow_eq` supplies a locally constant splitting
$\alpha$ whose $n$th power is the fundamental cochain of this very cocycle.
Write $X$ for its extension by one as in `LocalCupShapiro`. With $A$ the
cochain of roots in `LocalCupRoots` and $J$ the Shapiro adjustment, set
$$
 H_\sigma=A_\sigma/(J_\sigma X_\sigma).
$$
The power identity `exists_adjustment` gives $H_\sigma^n=1$ entrywise.
Thus `LocalCupWeights.point` produces a finite geometric band point
$h(\sigma)$ over the global closure. Local constancy of all three factors
implies continuity of $h$.

Let $f$ represent the local factor set at this level. The splitting
identity gives $\partial X=\operatorname{spread}(f)\operatorname{spread}(a)$
for a scalar $a$ viewed as a constant function. With $s=p(\sigma)$,
$t=p(\tau)$, $x=q\dot u$, the formula for $\partial A$ yields
$$
 \frac{\mathrm{raw}_{\sigma,\tau}}
      {(\partial H)_{\sigma,\tau}\operatorname{spread}(f)}(q,u)
 =\frac{(\partial J)_{\sigma,\tau}(q,u)\operatorname{spread}(a)(q,u)}
       {R(s,t,x)}.
$$
The left side takes values in $\mu_n$. The right side is constant on each
coset $qj_u(D_u)$ because $x$ is unchanged there. Applying `weight_cosets`
to the **quotient** therefore gives one. This step needs no torsion claim
about the separate factors on the right.

Now `weight_raw` evaluates the restricted finite cup, `weight_spread`
evaluates the projection of the localized factor set, and the translated
weight gives the decomposition action on $h$. Equality on every character
after `extendEquiv` gives the desired equality of band points. For
$v\notin S$ the spread of $f$ is identically one, so the same calculation
exhibits a coboundary.

## Arbitrary representatives and sections

Distinguishedness supplies $T$ and equality of the given class with the
class of the finite cup. Use the equality in the direction from the given
representative to the cup and restrict its comparison cochain along the
decomposition map. For the change from the canonical section datum to the
specified normalized section, take the coordinate of the former in the
latter. `Transgression.coord_mul` gives the factor-set comparison, and
localization followed by projection preserves products and intertwines
the actions. Multiplying these two continuous cochains with $h$ gives
$b$ with
$$
 c(\iota_v\sigma,\iota_v\tau)b(\sigma\tau)
   = b(\sigma)\,{}^{\iota_v\sigma}b(\tau)\,
       p_i\operatorname{loc}_v^P(\xi_{\mathrm{chosen}}(\sigma,\tau)),
$$
where $\iota_v$ denotes the absolute decomposition homomorphism.
