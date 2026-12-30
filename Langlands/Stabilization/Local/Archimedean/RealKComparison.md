# Comparison on a real K-space under (Hyp)

`RealKComparisonStatement` joins the geometric and spectral arguments of
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
IX.7.4, pp. 1107–1110. For a proper Levi in a real K-space it gives a
conditional form of IX.6.7, IX.6.9 and IX.6.10. The invariant weighted
identity (Hyp) on p. 1108 is a separate premise `D.Hyp`. The setting and the
remaining geometric premises `Induction`, `Links` and `Support` are those of
`RealKGeometry`. The distribution spaces carry the dual measure factors.

## Conclusions

* Rational theta, compact rational theta and compact theta agree with
  their assembled endoscopic maps on $K$-finite inputs. In the rational
  comparison both outer maps act on the common compact inclusion at the
  top Levi.
* For **every** presentation $\pi=\sum_e\operatorname{transfer}_e(q_e)$
  of a normalized tempered input,
  \[
    \rho(\pi)=\sum_e\rho^E_e(q_e).
  \]
  Each `FirstSpectrum.rho` on the right sums the transfers of stable
  coefficients with the endoscopic factors of IX.6.8(2). By the transfer
  spanning assumption this computes the endoscopic coefficient on the whole
  input space and identifies it with the ordinary coefficient.
* The sum of the first compact integrals on each presentation of a regular
  orbital distribution equals the ordinary compact integral on the sum of
  the dual transfers. In particular any linear extension realizing the first
  integrals agrees with `realComponentSum` on the transfer range, the domain
  relevant for IX.6.10.

## Spectral hypotheses

`F` and `B` are the families of first rational and first compact rational
maps. Their transferred values agree with the respective assembled maps.
For `F`, assume the stable tensor range, stable height identities,
compatibility with the constant term, and transfer of the unshifted readings.
Separation at zero, translation and dense interpolation for the Levi pairing
are the inputs of `RhoSpectrumStatement`. Use the ordinary height formula
and the same Schwartz Fourier convention `heightCoefficient` as in IX.6.8.
Assume all tempered inputs have transfer presentations. For each elliptic
input one such presentation must give a tensor difference in the image
of $U\otimes L$, where $L$ is the elliptic subspace.

`Y` reads the height coefficient on a shifted contour and agrees at zero
shift with `Y₀`. For `B` assume bounded transfer on finite types, the sum
formula for the shifted readings on elliptic inputs and stable chamber
cancellation uniformly on each set of types. Every input belongs to a finite
set of types. Assume ordinary chamber cancellation and uniform finite polar
bounds on the ordinary compact rational row and the stable summands of the
first compact rational maps. The chamber partition, cuspidality
of the rational differences, detection by elliptic tests across components,
shift independence and entire spectra for compact classes, and the complex
interpolation and gamma data in `RealSpectralComparisonStatement` are also
inputs. These assumptions concern the rows and pairings used in (3) on
p. 1108 and the continuation argument on pp. 1109–1110.
