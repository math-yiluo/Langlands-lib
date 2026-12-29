# The field of a branch over a disc

Write $O=k[[t]]$ and $K=k((t))$. The algebraic step in `DiscBranchStatement`
is to express a normal integral scheme $W$ finite flat over
$\operatorname{Spec}O$ as the spectrum of the integral closure of $O$ in a
finite extension of $K$.

The private lemma `branch_field` starts with an integrally closed domain $B$
finite and flat over $O$. Flatness over the domain $O$ gives torsion freeness,
so the map into the nonzero algebra $B$ is injective. It extends to a map
$K\to F=\operatorname{Frac}B$ compatible with the $O$-algebra structure on
$F$. Every element of $B$ is integral over $O$ by finiteness. Conversely, an
element of $F$ integral over $O$ is integral over $B$ and hence belongs to
$B$. This identifies $B$ as an $O$-algebra with the integral closure of $O$
in $F$. The fraction field extension is algebraic by
`isAlgebraic_of_isFractionRing`. Thus `IsIntegralClosure.isLocalization`
identifies $F$ with the localization of $B$ at the nonzero elements of $O$.
Localizing the finite module gives $[F:K]<\infty$.

In `NeutralKernel.Support.Disc.branch_iso`, finiteness over the affine disc
makes $W$ affine. The lemma
`EtaleNormalLocallyIrreducible.isDomain_isIntegrallyClosed_sections` applied
to the whole scheme gives the domain and integral closedness properties of
$B=\Gamma(W,\mathcal O_W)$. Writing the structure map in affine coordinates
transfers finiteness and flatness to $B$. Now `branch_field` gives $F$ and
the algebra isomorphism. The ring $O$ is Henselian by completeness at its
maximal ideal $(t)$, so
`Stacks.DiscreteValuationRing.Ramification.isLocalRing_integralClosure`
gives locality of the integral closure. Taking spectra and using the affine
presentation of $W$ gives the required isomorphism over the disc.
