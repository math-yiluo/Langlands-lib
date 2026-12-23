# Changing the height lattice on shifted contours

`EndoscopicSpectrum.ShiftedPeriodsStatement` isolates the passage from the
elliptic spectral identity of Mœglin–Waldspurger, *Stabilisation de la formule
des traces tordue*, vol. 2, VIII.3.6 (pp. 965–966), to the lattice intersection
in VIII.3.7 (p. 968). Use a common origin for the two affine height spaces.
Write $Γ$ for the stable height lattice and $Λ$ for the ordinary one. Both are
full and each element of $Γ$ has a positive integral multiple in $Λ$.

Suppose that the stable function $f$ is rational with denominator list $L$
on the specified coroot rays and that $b$ on the ordinary imaginary torus
agrees with $f$ at all common imaginary parameters. For instance one may take
$b$ to be the series of a single summand with coefficients supported in the
intersection, as in `EndoscopicPeriods`. There is a continuation $F$ of $b$
with denominator list $K$ on the same rays. Every shift deep for $K$ is deep
for $L$ in the same direction. For any such shift $ν$ and any $x∈Λ$,

* if $x∈Γ$, the coefficient of $F$ at $x$ equals the coefficient of $f$ at $x$,
* if $x∉Γ$, the coefficient of $F$ at $x$ is zero.

Both coefficients include the inverse exponential on the shifted contour and
use Haar probability on their respective tori. The implication for shifts
allows one list $K$ to serve in all chambers. The continuation here is
existential. The imaginary values are prescribed even at zeros of the
denominator, while the rational identity is required off its zeros.

The comparison follows by projecting the stable numerator by ordinary periods.
These translations preserve the Fourier coefficient at each ordinary height.
A stable period detects heights outside $Γ$. On the intersection one can
compare normalized Haar integrals using a common integer multiple of the
stable lattice inside the ordinary one.
