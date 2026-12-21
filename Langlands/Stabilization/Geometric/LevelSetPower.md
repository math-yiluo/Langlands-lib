# Powers of a multiplier on the support of a distribution

`Langlands.Stabilization.Geometric.LevelSetPowerStatement` states a local
analytic lemma for separating translated distributions by smooth functions.
It allows a singular zero set and requires no regular value hypothesis.

## Statement

Let $\Omega$ be open in a finite-dimensional real normed vector space $E$.
Let $T$ be a continuous complex-linear functional on the space of smooth
compactly supported complex tests on $\Omega$. Fix a compact
$K\subseteq\Omega$. There exists $m\in\mathbb N$ with the following property.

Take any $b:E\to\mathbb C$ smooth on $\Omega$ such that $T$ vanishes on
all tests with closed support contained in $\{x:b(x)\ne 0\}$. For every
$n\ge m$ and every test $f$ with closed support in $K$, the function
$g=b^n f$ is a test on $\Omega$ and $T(g)=0$. The same $m$ works for
all such $b$ and $f$ on $K$.

## Origin and use

James Arthur, *A stable trace formula I. General expansions*
(`arthur-stable-trace-formula-I`), §1 pp. 16–18, allows distributions
supported on finitely many classes modulo central data. At archimedean
places the space can contain radial derivatives. Thus for the central
translates in *A stable trace formula III. Proof of the main theorems*
(`arthur-stable-trace-formula-III`), §9 pp. 129–131, the vanishing of
$b$ on such a support need not give $T(bf)=0$. The statement here is a
derived sufficient condition for a **power** to annihilate the distribution
on a fixed compact set.

The finite order bound on a compact set explains the exponent. Write $r$
for an order bounding $T$ there and take $m=r+1$. A bound for real input
tests is given by
`Langlands.HarmonicAnalysis.exists_bound_smoothDistributionCompactOrder`
in `Langlands.HarmonicAnalysis.Distribution.SmoothCompactOrder`.
One can restrict $T$ to real inputs and split a complex test into real
and imaginary parts.

Choose a smooth compactly supported $\eta$ on $\mathbb C$ equal to one
near zero and put $h(w)=w^n\eta(w)$. For $t\ge1$ the test
$$
 g_t(x)=t^{-n} h(t b(x))f(x)
$$
agrees with $g$ near every zero of $b$ in $\Omega$, so $T(g_t)=T(g)$.
The chain and product rules bound its derivatives of order $j\le r$
uniformly on $K$ by $C_j t^{j-n}$. The constants may depend on $b,f,n$.
The bound tends to zero, giving the claimed vanishing.

For a separating function $\chi$ with value $a$ along a support, take
$b=\chi-a$. The exponent may vary with the compact set. In applying
`CentralTranslateStatement`, one can first restrict the test space to
the orbit span of a fixed test under support-preserving multipliers.
The first conclusion there isolates the chosen translate on that span.
Independence, if used, is then needed on the full test space after
varying the original test. This local statement does not supply the
passage to charts, central quotients or global distributions.
