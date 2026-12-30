# Regular elliptic classes and the power map

`IsKPEllipticClass` means that the conjugacy class contains a regular
elliptic element. `isKPEllipticClass_mk` verifies this on any representative.

Take a field $K$ of characteristic zero containing a primitive $n$th root
of unity, $n>0$, positive rank $r$ and Mezo's first assumption for $n,r,c$.
The theorem `kpElliptic_power_iff` shows that $x^n$ is regular elliptic
exactly when $x$ is. The implication from the power is
`kpTrace_elliptic_of_power`. For the converse, the irreducible characteristic
polynomial makes $x$ primary. `KPPrimary.mem_power_adjoin` therefore gives
$x=q(x^n)$ for some polynomial $q$ over $K$. Use the field obtained by
adjoining a root $a$ of the characteristic polynomial of $x$. Evaluation at
$x$ embeds it into the matrix algebra. With $y=a^n$, the minimal polynomial
of $y$ divides the characteristic polynomial of $x^n$. On the other hand
$q(y)$ has minimal polynomial the characteristic polynomial of $x$, so
$[K(y):K]\ge r$. Equality of the monic polynomials for $y$ and $x^n$
follows by the degree bound. Irreducibility gives separability here.

`kpEventually_sum_elliptic` compares two families $f_i,g_i$ on rational
classes supported on respective fixed finite sets. Suppose each regular
elliptic nonpower eventually has zero $g_i$ value. For each regular elliptic
$x$ assume the eventual equality
$$
  \sum_{a\in\mu_n(K)} f_i([a x]) = g_i([x^n]).
$$
Then the sums of $f_i$ and $g_i$ over their regular elliptic classes are
eventually equal. This allows the thresholds to depend on the representatives
and the values to vary among the scalar translates.

The proof restricts both functions to the elliptic locus and sums the
first by fibres of `kpClassPower`. Over an elliptic power,
`KPPrimary.tsum_powerClass` reduces that fibre to the scalar translates.
Over an elliptic nonpower the fibre is empty. Over any other class the
restricted terms vanish by preservation of regular ellipticity. Only the
union of the second support bound with the image of the first needs a
common threshold, which exists by finiteness. This argument supplies the
summation step independently of the source of the two eventual identities.
