# Local density from an invertible strict derivative

`StrictDensityStatement` isolates a local change of variables used to obtain
the product density in `FiberCharts` from a derivative calculation. The
motivation is the proof of Proposition 4.8(a) in Varma, *On descent and the
generic packet conjecture*, §4.3, pp. 130–131. The result is a general
ultrametric chart lemma derived from `Analysis.exists_strictDerivative_ballChart`.

Let $E$ be a proper ultrametric normed space over a nontrivially normed field,
with Borel additive Haar measure $\mu$. Let $X,Y$ be topological spaces with
measurable structures and measures $\alpha,\beta$. For an open partial
homeomorphism $e:E\to X$, `ChartDensity μ α e` means that zero belongs to the
source and $\alpha(e(K))=\mu(K)$ for all compact sets $K$ in some neighborhood
of zero. Impose this condition on $e$ and the corresponding condition with
$\beta$ on a chart $t:E\to Y$, using the same $\mu$.

Suppose $f:X\to Y$ is continuous at $e(0)$, maps it to $t(0)$, and
$t^{-1}\circ f\circ e$ has invertible strict derivative $A$ at zero. Then
$f$ agrees on a neighborhood of $e(0)$ with an open partial homeomorphism $d$
whose source is that neighborhood. For every compact subset $K$ of the source,
$\beta(d(K))=\Delta(A)\alpha(K)$ in real-valued measures, where $\Delta(A)$
is the additive Haar character of the underlying continuous additive
automorphism. This convention gives the factor for images.
