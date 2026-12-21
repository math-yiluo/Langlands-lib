# Almost compact support and the product of cutoff spaces

Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1 (2016), V.1.2, printed pp. 468–469, define the domain used in the
extension of $\phi_{\tilde M}$. The formulas here are the unnumbered
cutoff and compatibility formulas spanning the page break and the description
of zero neighborhoods on p. 469. This part precedes the invariant quotient.

## Full smooth tests

Write $X=\tilde G(\mathbb R)$, $A=\mathcal A_{\tilde G}$ and
$H=H_{\tilde G}:X\to A$ in the application. The statement works for any map
between Hausdorff second countable finite-dimensional real smooth manifolds
without boundary, modeled on `E` and `V`, respectively. This allows affine
height coordinates. Only the values $H(x)$ enter the formulas. No smoothness
of the map, group law, choice of height origin or induction hypothesis is
needed for this assertion.

$D(X)=C_c^\infty(X,\mathbb C)$ is `Langlands.Analysis.ManifoldTestFunction 𝓘(ℝ, E) X`.
It consists of all smooth compactly supported tests, with no restriction of
$K$-finiteness. Use `letI := testTopology E X` for its usual locally convex
topology. The definition takes the finest locally convex real vector topology
for which each `ManifoldTestFunction.ofOpenChartTest` is continuous. These maps
extend by zero from the open chart targets with Mathlib's test function LF
topology. This is the chart description of the test function topology.
Compact supports can be covered by finitely many chart neighborhoods and a
smooth partition of unity decomposes a test into pieces there. The default
subtype topology would only give pointwise convergence. The analogous space
$D(A)$ serves as an index set, so no topology on that index set enters the
product.

## The cutoff map

`almostCompact E V H` is the complex submodule
\[
 C^\infty_{ac}(X)=\{ f:X\to\mathbb C\mid
       \forall b\in D(A),\quad x\mapsto b(H(x)) f(x)\ \in D(X)\}.
\]
`cutoffFamily E V H` is the complex linear map $T$ into $D(X)^{D(A)}$ with
$(Tf)_b(x)=b(H(x)) f(x)$. The topology `almostCompactTopology E V H` is
induced by $T$ from the product. MW fix Haar measures in V.1.2. These formulas
involve only multiplication of scalar functions, so no measure factor occurs.

`AlmostCompactPresentationStatement` says that $T$ is a closed embedding
with image the space $P$ defined by `CompatibleCutoffs`, namely
\[
 \forall b,c\in D(A),\ \forall x\in X,\qquad
 c(H(x))\varphi_b(x)= b(H(x))\varphi_c(x).
\]
In particular the map is a homeomorphism onto $P$. A set $U$ is a neighborhood
of zero exactly when it contains all $f$ satisfying $(Tf)_b\in W_b$ for
$b$ in some finite subset of $D(A)$, for a family of zero neighborhoods
$W_b$ in $D(X)$. The sets $W_b$ outside this subset can be the whole space.
The statement concerns the test spaces alone. It makes no assertion about
weighted characters or the construction of $\phi_{\tilde M}$ on the quotient.
