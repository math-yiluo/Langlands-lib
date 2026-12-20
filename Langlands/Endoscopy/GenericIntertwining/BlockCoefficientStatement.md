# The block local coefficient on the convergence chamber

`BlockModels.ChamberCoefficient` states the product formula on actual GL
intertwining integrals. It is derived from the local coefficient convention
and multiplicativity in AGIKMS, *Local intertwining relations and
co-tempered A-packets of classical groups*, arXiv:2410.13504v3,
§§2.1–2.4 (pp. 36–44). The form here restricts to nonarchimedean block
induction and uses the Rankin–Selberg expression for each exchange.
This file states the formula and does not prove it.

Fix irreducible tempered blocks, any permutation $w$, a nonzero functional
$\omega$ on the inducing tensor with the specified Levi Whittaker character,
and Jacquet families on the two block models. The target inducing functional
is $\omega$ composed with the inverse of `tensorReindex`. Both families
use the self-dual measure for the same character. For each `BlockLine.Operators`
presentation $X$, `ChamberEquation` requires a real bound $b$ such that for
all $s$ with $\Re(s_i-s_j)>b$ for every inversion $(i,j)$, every map $J$
satisfying `IsIntertwiningIntegral` obeys
\[
 \left(\prod_{(i,j)\in\mathrm{Inv}(w)} \gamma_{ij}(s_i-s_j)\right)
 \Omega'_{ws}(J f)=\Omega_s(f).
\]
The two evaluations use `source` on the respective models. The integral
uses the signed representative and self-dual measure. Each `pairGamma` is
`polynomialGammaExpression` with the epsilon data and L-polynomial of the
ordered pair $\pi_i\times\pi_j^\vee$ and the L-polynomial of the dual pair
$\pi_i^\vee\times\pi_j$ supplied by $X$. The presentation supplies the
factor data. The identity concerns all unnormalized integrals on the
chamber and makes no stabilizer or twisted matching assumption. For the
identity permutation the region is unrestricted and the product is one.
