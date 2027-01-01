# The normalized limit for a repeated cuspidal block

Fix a number field with compact additive adelic quotient. Let $T,T'$ be
cuspidal operator realizations of rank $r+1$. The results on the sign and
limits assume that both are trivial on the split centre and that their
realizations are contragredient. Thus the pair in the section convention
$T$ and the dual of $T'$ consists of two copies of the same class.

## The completed scalar

`IsSelfPairScalar` packages the choices for `rankOneNormalizingScalar`
from `GeneralLinearResidualRankOneSign`. Use cuspidal spectral presentations
with irreducible admissible components, the same presentations interchanged
for the dual pair, finite factor data for the standard global character,
a finite set outside which these data are unramified, and compatible
archimedean parameters. For a meromorphic completed pair function $\Lambda$
with these factors and the completed epsilon product $E$ with archimedean
units 1, the scalar is the meromorphic normal form of
$$ R(s)=\frac{\Lambda(s)}{\Lambda(s+1)E(s)}. $$

`exists_selfPairScalar` takes the parameters and finite factor choices from
`cuspidalPairGlobalFunctionalEquation` and the completed function from
`cuspidalPairPole`. For any such scalar `IsSelfPairScalar.sign` proves
analyticity at zero and $R(0)=-1$. The finite set may differ from the one
in the functional equation. Enlarging both to their union preserves each
product since the extra factors are 1. The two completed functions agree
on a common right half-plane by uniqueness of the Euler product, hence as
meromorphic germs. `rankOneNormalizingScalar_congr` transfers the scalar to
the function with the pole profile. The sign follows from
`rankOneNormalizingScalar_at_zero_of_swappedCompletedEquation`.

## The limit and the point test

For a function $\varphi$ on the adelic group of rank $2(r+1)$ and an adelic
point $g$, `IsNormalizedSwapLimit` means that some such $R$ and some
meromorphic continuation $M$ of the line integral from a right half-plane
satisfy $M(s)/R(s)\to x$ through nonzero $s\to 0$. This is a derived
criterion for `ExcludesFixedValue` in `GeneralLinearResidualDatumPointExclusion`.
Multiplication by $R$, which is nonzero near zero, gives the ordinary limit
$-x$. All continuations agree on a punctured neighborhood by meromorphic
uniqueness. This proves `ordinary` and `unique`, even if the choices of
scalar are different. For a section `IsSection T T' φ`, the pole profile in
`blockSwapPointEstimates` gives a continuation of nonnegative order at zero.
Its normal form is analytic there, and division by $R$ yields existence
in `exists_unique_normalizedSwapLimit`.

For $y\ne 0$, `exclusion_iff` identifies exclusion with $x\ne -y$. An
analytic representative takes the ordinary limit at zero. Conversely,
setting $M(0)=-x$ gives continuity and hence a removable singularity, and
preserves agreement with the integral sufficiently far to the right.
Taking $T'$ to be `dualRealization T`, the last theorem deduces the Levi
point test if at each nonzero Levi evaluation $y$ the normalized limit is
$c y$ for some real $c\ge 0$. This last proportionality is a hypothesis.
