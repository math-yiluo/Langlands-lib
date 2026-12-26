# The absolute factor on the distinguished ordinary row

`Langlands.Endoscopy.Tempered.OrdinaryKostantFactorStatement` is a
conditional calculation for the coefficient comparison of AGIKMS,
arXiv:2410.13504v3, Appendix D.4, pp. 188–189, with the normalization
from D.3. The factor excludes the square root of the Lie discriminant.

Work over a nonarchimedean local field of characteristic zero with a
separable closure. Use the source pinning of an ordinary context whose
source is its own quasi-split model. Let $X_i$ be the source representatives
of an ordinary row and $y$ a rational Kostant value for a regular Cartan
vector $z$ in a Kostant chart. Suppose $b_i$ transports $y$ to $X_i$ and
$b_{i_0}$ is Galois fixed. Use torus splitting data $S$ at $y$, with
$S.g$ taking $y$ to $z$ in the chart, and a character $\chi$ on the
locally constant first cohomology of the torus. Assume the correction
of $S$ in the chart is the pinned correction for each Galois translate
and reduced word, using supplied root maps for a principal expansion.

Use the following explicit absolute normalization. The ordinary factor
on the row is given by `Outer.WhittakerFactors.weight` with epsilon
$\epsilon$. Write $\Delta_w=\epsilon\Delta_s$ and
$\Delta_s=e\Delta_{\rm opp}$ with $\Delta_{\rm opp}\ne 0$ and
$e\in\{1,-1\}$. The root term is the Lie root product with root values
as $a$-data. For each transporter $q$ from $y$ to $X_i$ the inverse product
of the splitting and pairing terms is
$e\chi([S.\mathrm{atTransporter}(q)])$. Here the class uses the full
inverse splitting cocycle multiplied by the transported relative cocycle.
These identifications are inputs. In particular the ratios specified by
`LieTrace.OrdinaryGeometry` alone do not determine this normalization.

The inverse splitting class at $y$ is trivial. Let $\kappa_i$ be $\chi$
evaluated on the relative class of $b_i$, and put $\Lambda_i=\kappa_i$
in the prime convention and $\Lambda_i=\kappa_i^{-1}$ otherwise. Then
$\Lambda_{i_0}=1$ and the ordinary factor at $X_i$ is
$\Delta_w\Lambda_i/\Delta_{\rm opp}$. In particular the distinguished
factor is $\Delta_w/\Delta_{\rm opp}$, with the change of splitting
accounted for by $e$.
