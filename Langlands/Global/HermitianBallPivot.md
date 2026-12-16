# The pivot near the identity

Let $a$ be symmetric in a finite dimensional real normed algebra with
involution $\tau$. For parameters $p,b,s$ with $s$ skew, use the pivot of
`HermitianUnitaryPivot` with unit coordinate $1+b$ near zero and last
coordinate $q=s-\tau(p)ap/2$. The identity
$\tau(p)ap+q+\tau(q)=0$ ensures that this is a frame isometry.
`frameNearbyUnit` gives the value one whenever $1+b$ is not a unit.
That extension does not affect the derivative at zero by openness of
the unit locus.

For continuous real linear choices of the parameters, the strict first
variation of `frameBallPivot` on a fixed triple $(x,y,z)$ is

$$ (py,by,sy-\tau(p)ax-\tau(b)z). $$

Indeed the quadratic term of $q$ has derivative zero at the origin,
and inversion of $\tau(1+b)$ contributes $-\tau(b)$ there. The proof uses
the strict product and inverse rules in the complete normed algebra.

Conjugating the pivot at $b=0$ by the interchange of hyperbolic
coordinates gives `frameBallRadical`, whose variation is
$(pz,sz-\tau(p)ax,0)$. Finally `hasFrameVariation_line` takes a family
of line isometries through the identity with strict derivative $d$ and
computes the variation of its extension on triples as $(dx,0,0)$, with
$d$ evaluated on the parameter increment. The results use the evaluation
formulation in `HermitianFrameVariation`.
