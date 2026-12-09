# The complex rank-one Mellin numerator in finite test jets

Let \(A(t,\theta,y)\) be smooth in \(y\) with support in a fixed compact
set \(K\) for each pair \((t,\theta)\). `compactTestJetPolarAmplitude`
takes the finite jet in \(y\) through order \(q\), and
`compactTestJetPolarNumerator` applies `polarAmplitudeNumerator` to the
jet-valued amplitude.

The holomorphy theorem assumes that the amplitude is continuous in the
jet norm and that \(A\) is jointly smooth for \(-1<t<1\). On that
strip, `contDiffOn_compactTestJetSlice` gives joint smoothness in the
jet norm. For a holomorphic parameter \(u\), the numerator is
holomorphic where \(\operatorname{Re}(2u)>-(N+1)\).

On \(\operatorname{Re}u>0\), suppose the scalar kernel for each \(y\) is
continuous in the root variable and satisfies `HasPolarAmplitude`.
Continuous linear evaluation through the angular and radial integrals
recovers the scalar integral multiplied by `denominator (N + 1) (2 * u)`.
The radial weight has integrable norm on \((0,1]\), while the angular
integral is over a bounded interval with continuous integrand. These
facts justify commuting evaluation with both Bochner integrals.
