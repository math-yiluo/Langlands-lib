# Vector mass in the lifted opposite chart

Let \(p:\widetilde G\to G\) be a finite central cover with an ambient-regular
minimal parabolic pair. Use a locally compact Hausdorff second-countable
covering group and a locally compact lifted contracting parabolic. Let the
compact group carry a Borel Haar measure invariant on both sides, and let the
compact Levi carry a left-invariant Borel probability measure. The coefficient
space is a complex Hilbert space with an isometric Levi action.

Write \(\Lambda\) for the modular measure in the opposite chart and
\(\mathrm{mass}(N)\) for the integral of the \(N\)-th power of the
determinant weight. The definition `coverOppositeVectorMass` gives
\[
z_\nu=\frac{1}{\mathrm{mass}(N)}
\int \mathrm{coverOppositeMatrixSeed}(\nu,\mathrm{seed},N,Y)\,d\Lambda(Y).
\]
The definition `coverNormalizedSplitMatrixCoefficient` divides the compact
coefficient of the split translate by its modular split scalar and
\(\mathrm{mass}(N)\).

Given a continuous compact seed, a compact parameter set \(Q\), a radius
\(\rho>0\) and a tolerance \(\epsilon>0\),
`exists_coverNormalizedSplitMatrixCoefficient_sub_vectorMass_le` chooses a
single positive determinant power \(N\) with positive mass and constants
\(A\ge 0\) and \(\delta>0\). For all \(\nu\in Q\) it gives
\(\|z_\nu-\mathrm{seed}(1)\|<\epsilon\). If the inducing section extends the
localized seed on the compact group and the continuous test \(v\) is
right Levi-covariant with
\(\|v(c(Y))-v(1)\|\le D\|Y\|\) on \(\|Y\|\le\rho\) for \(D\ge 0\),
the normalized coefficient at split time \(s\ge 0\) differs from
\(\langle v(1),z_\nu\rangle\) by at most
\[
A e^{-s\delta}(\|v\|_\infty+D).
\]
Here \(c\) is the lifted compact coordinate of the opposite exponential,
and the Hermitian product is linear in its second slot.

`exists_coverNormalizedSplitMatrixCoefficient_sub_vectorMass_le_with_lower_bound`
also takes a lower bound for \(N\). The choice from eventual localization
can be made beyond both this bound and the moment integrability threshold.

For any finite Borel measure on the lifted compact group,
`exists_coverOppositeMatrixSeed_moment_le` bounds the integral of any
prescribed polynomial moment of the localized seed uniformly on a compact
parameter set and for all sufficiently large powers. Polynomial growth of
the split twist gives an integrable envelope, and monotonicity of the powers
of the weight in \([0,1]\) preserves it. Uniform localization gives the
vector mass bound. The modular integral identity puts the dilation on the
test, and the polynomial difference estimate and weighted first moment
control the integrated contraction error.

Bernstein–Krötz use the scalar integral of the spherical seed as the
leading factor in §12.1.4, Theorems 12.2 and 12.3. The lifted estimate
uses the modular change of variables and retains the vector integral for
use in compact averaging with a nontrivial inducing representation.
[*Smooth Fréchet globalizations of Harish-Chandra modules*](https://arxiv.org/abs/0812.1684)
