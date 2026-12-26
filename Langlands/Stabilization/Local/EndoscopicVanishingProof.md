# Vanishing of the endoscopic chamber sum

`EndoscopicSpectrum.endoscopicVanishing` proves
[`EndoscopicVanishingStatement`](EndoscopicVanishing.md), the spectral
argument in the proof of the proposition of Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 2, VIII.3.7, printed
p. 968 (source identifier `moeglin-waldspurger-2016-twisted-stabilization-2`).
Its two components are `firstVanishing` and `assemblyVanishing`. The proof
below is the one implemented in Lean.

## Linear combinations

`Vanishes` is closed under addition, scalar multiplication and finite sums.
For a sum, concatenate the two pole lists. The denominator of the
concatenation is the product of the two denominators, so $F+G$ has poles in
it with numerator $f\,D_K+g\,D_L$, where $f,g$ are the numerators of $F,G$
and $D_L,D_K$ the denominators, which are regular as products of monomials
minus constants (`denominator_regular` from
[`EndoscopicSpectrumProof`](EndoscopicSpectrumProof.md)). A system of
contours deep for the concatenation is deep for
each list. On such contours the integrands of the shifted coefficients of
$F$ and $G$ are continuous by `rational_contour` and `regular_contour`,
hence integrable on the compact torus (`shift_int`), so the chamber
coefficient of $F+G$ is the sum of those of $F$ and $G$. A constant factor
keeps the pole list and passes through the integrals and the finite sum. The
zero function vanishes with the empty pole list, which gives finite sums by
induction (`vanishes_sum`).

## The first maps

`firstVanishing` takes the chamber restriction formula
`Schwartz.ChamberRestrictionStatement` as hypothesis. For each stable summand
$F_i$, keep the pole list $L$ supplied by the hypothesis for the symmetric
subset $S_i\subseteq R$. Its rays are coroot rays of $S_i$, hence of $R$, and
it clears $F_i$. Given a system of contours deep for $L$ in the chambers of
$R$, `Chamber.chamberInversion` for $S_i$ provides a direction for every
chamber of $S_i$ and shows that large multiples of each direction are deep
for $L$. Choosing one such multiple in each chamber gives a system deep for
$L$ in the chambers of $S_i$. The restriction formula identifies the chamber
coefficient of $F_i$ for $R$ and the weights $ω$ with the chamber coefficient
for $S_i$ and the restricted weights on the new system, which is zero by
hypothesis. Closure under finite linear combinations concludes.

## Change of lattice

Let $c$ be a sequence on the common height space vanishing off $Λ$ and off
$Γ$, whose series on the torus of $Γ$ is the imaginary restriction of a
function $f$ with the vanishing property. Two lemmas from
[`EndoscopicPeriodsProof`](EndoscopicPeriodsProof.md) identify the imaginary
values. By `series_ambient` both series are the same sum over the common
height space. By `contour_zero_mk` the unshifted contour at the class of
$μ$ is the point with parameter $iμ$. Thus the ordinary series agrees with the lift of
$f$ at every imaginary parameter, and `shiftedPeriods` applies to the pole
list $L$ of $f$. It provides a continuation $F$ of the ordinary series with a
new pole list $K$ on the same rays, such that every shift deep for $K$ is deep
for $L$ in the same direction. For a system of contours deep for $K$, at an
ordinary height in $Γ$ every shifted coefficient of $F$ is the corresponding
coefficient of $f$, so the chamber coefficient is that of $f$, which is zero.
At an ordinary height outside $Γ$ every shifted coefficient of $F$ is zero
(`descend_vanishing`).

## The sum over elliptic data

`assemblyVanishing` takes `Schwartz.FourierSeriesStatement` as hypothesis.
For each $i$, `descend_vanishing` gives a function $F_i$ continuing the
ordinary series of $c_i$ with the vanishing property for the Haar probability
of the torus of $Λ$. The sum $\sum_i F_i$ has this property by
`vanishes_sum`. The restriction of $c_i$ to $Λ$ is rapidly decreasing, since
it vanishes off $Γ_i$ and a bound $C$ on $Γ_i$ gives the bound $\max(C,0)$
on $Λ$. The lemma `rapid_summable` from `EndoscopicSpectrumProof` applies
the Fourier series hypothesis with the Haar probability of
`Spectral.spectralMeasure`. Thus each of these series is summable, so
the series of $T=\sum_i c_i$ is the finite sum of the series of the $c_i$.
Hence it is the imaginary restriction of $\sum_i F_i$.
