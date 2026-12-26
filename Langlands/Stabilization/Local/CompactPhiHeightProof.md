# From imaginary twists to the extension of the compact map

The theorem `compactPhiHeight` proves `CompactPhiHeightStatement`. Let `T`
be a linear map that represents the compact weighted characters. Then `T`
respects ambient height multipliers (`OrbitalChart.RespectsHeight`), and
it has a unique extension to almost compact tests that still satisfies
the multiplier law (`OrbitalChart.IsExtension`). The proof follows
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, VIII.1.4(5)–(6), pp. 943–944. As in the source, it reduces (5)
to a single height and uses Fourier analysis on the imaginary torus.

**The compact character at one height** (`WeightedTwists.eigen`). Cut the
input to height $y$. By `Spectral.translate_contour`, translation by an
imaginary parameter maps the deep contour of each chamber to itself.
`DeepShift.nonzero` therefore keeps both evaluations in `WeightedTwists`
off the polar divisor. The transformation law pulls the phase at $y$
through each shifted integral and both sums. So the compact weighted
character of the cut input also changes by the phase at $y$ under the
twist `lift i ν`. In MW the corresponding relation for the original
weighted character follows from the support of $f$. Here it is the
hypothesis `WeightedTwists`.

**The multiplier law at one height.** Choose a compact representative
$\varphi$ of the orbital class of the cut input under `T`. The trace
identity `Represents` and the hypothesis `InducedTwists` turn the phase
relation into one for the twisted distributions of $\varphi$. The Fourier
criterion `heightCutoff` (second part of `HeightCutoffStatement`) then
gives the multiplier identity $D(b\varphi) = b(y)\,D(\varphi)$ on each
trace. Here $b$ is applied to the ambient height `A.height`. The traces
separate classes (the first part of `PaleyWiener`). Hence multiplying
$\varphi$ by $b$ of ambient height multiplies its class by $b(y)$. The
height factorization `A.height = p ∘ D.height` turns that multiplier
into a `D.compactCut` by $b \circ p$. Evaluating an orbital integral with
`OrbitalChart.atHeight` gives
$b(p(\mathrm{ht}\,j))\,e_j = b(y)\,e_j$ for the $j$-th orbital value
$e_j$.

**Assembly.** `heightMultiply_expansion` supplies one finite set of
heights $F$ with $C.\mathrm{compactCut}\,b\,f = \sum_{y\in F}
b(y)\,C.\mathrm{compactCut}(\mathrm{point}\,y)\,f$ for every $b$. With
$b = 1$ this decomposes $f$ itself. Summing the identity of the previous
step over $F$ gives the multiplier law VIII.1.4(5). For (6),
`compactPhiConstruction` provides the uniform level of `T`
(`OrbitalChart.UniformLevel`). The third part of `orbitalExtension` then
gives existence and uniqueness of the extension.
