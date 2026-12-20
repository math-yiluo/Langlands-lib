# Extending the covering word expansion from squares to arbitrary tests

`KPArchWordExtensionStatement` is an internal linear extension principle for the expansion in `KPCoverPacketWordsStatement`. Let $T$ be the smooth compact test space on a second countable locally compact Hausdorff real Lie group with finite-dimensional vector space model and Borel Haar measure. Write $C(s)$ for `kpManifoldCorrelation` and $B(s)$ for its finite character projection `kpArchTestSquare` for a homomorphism from a finite group and a complex character of that group. Assume the $C(s)$ span $T$ over $\mathbf C$, as in `KPArchCorrelationSpanStatement`.

Take a complex Hilbert space, a set $D$ of subspaces for computing `kpDiscreteTraceWeight`, a system $z$ of outside pairs on all subspaces, a target system $y$ and a family $i(k)$ of subspaces. For each real label $r$ and finite test index $f$ suppose $Z_{r,f}$ is a linear map from $T$ to bounded operators with $Z_{r,f}(B(s))=Z_{r,f}(C(s))$. Fix bounded word operators $J_l$ and scales $c_l$.

Assume that for each $L=Z_{r,f}(C(s))$ the operator is trace class. The diagonal weights $w$ satisfy `KPDiscreteWordSum` with values $c_l\operatorname{tr}(J_l L)$ and `KPDiscreteWordFibre` for $z,y,i$. At $i(k)$ they equal
$$
\mathbf 1_{d(k)=r}\,a(f,k)\,p_k(s),
$$
where $p_k$ is a `KPManifoldTraceFactor`. For each $k$ assume $a(f,k)\ne 0$ for some $f$.

Then there are complex linear forms $P_k$ on $T$ such that $P_k(C(s))=P_k(B(s))=p_k(s)$. Each $P_k$ is the trace of the integrated action of a continuous irreducible unitary representation with trace-class integrals on all tests. For every $b\in T$, trace class and both word properties hold for $Z_{r,f}(b)$, with the same formula at $i(k)$ using $P_k(b)$ instead of $p_k(s)$. These selected weights are summable in $k$.

The spanning hypothesis extends trace class by linearity. The support of a sum of weights lies in the union of their supports, so both the spectral bounds and the identification of the fibre survive finite linear combinations. The empty word then gives summability. This conclusion concerns scalar sums on each test and leaves the existence of a common infinitesimal character open.
