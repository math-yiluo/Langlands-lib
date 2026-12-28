# Computing the related sum with the splitting class

Let $m>0$, let $E$ be a complex chart with signs $s$, and take a common frame for $E$ with splitting cycle $q$ and strictly decreasing positive natural weights $w$. At a target $\delta$ with compact coordinates $u$ and signs $t$, assume a realizing complex chart exists and the eigenvalues are distinct. Fix an auxiliary sign vector $r$, a Weyl section $c'$ at $r$ and any character $\eta$ of the diagram-fixed torus cohomology.

`FactoredValue` describes a way to obtain a complex number $v$. Choose a realizing target chart $F$ with special transition from $E$, a normalized pairing and an equivalence for the compound torus restricting to that pairing as in `EllipticCompound`. For each signed order choose a special transporter of the scaled Lie element and a compatible lift representing the transport. The value is required to be `EllipticSliced.relatedSum` at $c'$ with the factors

$$
  \eta([q])^{-1}\,\operatorname{factor}(j,\tau,r,b,p_a,L_a),
  \qquad \tau=\operatorname{connectedCharacter}(r,b).
$$

Here $j$ is the compound equivalence, $p_a$ the lift and $L_a$ the stability proof for the tuple. `EllipticCross.factor` includes the reciprocal of the compound pairing. The condition uses the related sum alone, with no prescribed value from the packet or from a Weyl expansion.

For any weight $b$ vanishing on the distinguished plane, `CommonFrame.factored_eq` proves that all such choices give the Weyl sum of `EllipticExpansion` with nonzero chamber determinants. This sum equals the related sum with `blockFactor` at the same section. Indeed `lift_exists`, uniqueness of representatives and `first_injective` force the ordinary circle coordinates of the lifts, so `connectedCharacter_apply` gives the required character. Apply `EllipticExpansion.agreement` at real Weyl representatives and `EllipticWhittakerSum.with_factor` for the common frame. The latter uses the triviality of $[q]$. Finally `EllipticSliced.compare_sums` evaluates the real sum using the block factor.

For $b=\operatorname{stableWeight}(w)-\operatorname{torusRho}(m)$, `CommonFrame.factoredValue_iff` proves that this block expression is the unique attainable value. Existence uses the adjusted target chart and the transporter, pairing and lift witnesses of the common frame expansion. This is a consequence of the elliptic comparison in these coordinates, with no assertion that the finite sums are distribution characters.
