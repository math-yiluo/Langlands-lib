# Unfolding a lifted class on a compact window

Let $\Gamma$ be a discrete subgroup of a unimodular group $G$ and let
$L\leq\Gamma$. For a window $C\subset\Gamma\backslash G$ and a function
$v$ on $G$, `cutoffConjugatorOnQuotient` evaluates
$1_C(\Gamma g)v(g)$ at a representative of $Lg$. The computation lemma
shows that any representative works when $v$ is left $L$-invariant.

`integral_cutoff_periodization` assumes a continuous bounded test with that
invariance, a compact window and a compact set containing the windowed
support modulo $L$. It proves integrability on $L\backslash G$ and identifies
the integral there with the periodization integral over $C$. The proof uses
uniqueness of measures compatible with counting measure, boundedness on a
compact set and `LeftCosetSpace.integral_periodization_eq`. The window
indicator factors out of the periodization since every translate in the
sum has the same image in the rational quotient.

`projectedClassPeriod_unfold` applies this identity to a lift in a central
extension with an open quotient projection and a splitting of the discrete
subgroup. Here $L$ is the discrete stabilizer of the projected element.
`projectedClassKernel_eq_periodization` gives the series. A compactly supported
continuous function equal to one on the projected test support allows
`compact_cutoffOrbit_support` to supply the compact set. This argument,
derived from the translation argument of `KPRankTwoCutoffPeriodVanishing`,
retains the unfolded integral for further evaluation, including on Jordan
classes. It requires no invariance under the full centralizer.
