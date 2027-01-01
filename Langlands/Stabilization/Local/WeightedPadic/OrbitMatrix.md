# Matrix coefficients before summation on an ordinary orbit

`OrbitMatrixReduction` states an internal implication from
`OrbitMatrixAsymptotics` to `OrbitChambers` in the same representation
universe. The two propositions separate a calculation for individual
matrix entries from summation and the construction of distribution-valued
chamber families.

## Matrix entries and truncation

Take a characteristic-zero nonarchimedean local field, a source space $X$
with admissible character and any compatible orbit measure for its whole
fixed center $Z$. Write $G$ for the rational points. Use the image of the
left quotient measure under inversion on $G/Z$. An `OrbitWindow` gives
compact regions $W_k(x)$ there, independent of the ordinary Fourier data.
The parameter $x$ belongs to an additive group with a direction $v$ and
additive coordinates $Y$ in a finite complex coordinate space. For every
level and offset, $W_k(x+nv)$ must eventually contain each given compact set.

For each system of ordinary Fourier data and each ordinary component,
`OrbitMatrixAsymptotics` asks for an `OrbitMatrix` and a finite list of
`OrbitMatrixTerm`s, independent of the tests. Write $A_i(h,w)$ and $B_j(f,w)$
for two matrices of linear forms on compact tests, with $w$ in a measured
space. Each test uses only finitely many entries, uniformly in $w$. The
whole matrix $A(h)$ must vanish when the indicated Fourier component is zero.
The inner integral of `OrbitChambers`, with $f$ conjugated and no
`sourceWeight`, must be the sum over the two supports of

$$
 H_{ij}(q)=\int A_i(h,w)\overline{B_j(f,w)}K_{ij}(q,w)\,dm(w).
$$

The integrands must be integrable and each $H_{ij}$ continuous. The kernel
$K$ can include the density, character and both matrix coefficients.
No choice of bases or representation of $K$ is prescribed.

`OrbitWindow.Expansion` is required for the integral of each $H_{ij}$ over
$W_k(x)$. At level $k$ the approximation is a finitely supported sum
$\sum_\chi \chi(x)p_{k,\chi}(Yx)$ over additive characters with polynomial
coefficients. Its error tends to zero on each translated ray. The numbers
$p_{k,1}(0)$ must tend to the sum over the list of the integrals described
below.

## Entrywise constants

A term uses a compact Hausdorff space with finite Borel measure, a map
$t\mapsto w(t)$ to the original parameter space, a source Levi with
admissible character, and tempered representations $\tau_t$ there. At
$t$ there are scalar chamber families $c_i$ and $\overline{d_j}$. The
required integrand is continuous in $t$ for fixed entries and tests. It is

$$
 A_i(h,w(t))\overline{B_j(f,w(t))}\,
 (c_i\overline{d_j})_M(0),
$$

where the last factor is `familyZeroValue`. The contraction of $d_j$ with
$B_j(f,w(t))$ at auxiliary zero on each chamber must equal the trace of
$\tau_t$ on the normalized Levi constant test. For each nonempty face the
contraction of the face sums of $c_i$ with $A_i(h,w(t))$ must tend along
the regular set to a distribution applied to a proper Levi constant test.
The distribution and Levi may depend on the parameter and face. Thus the
face condition acts on the first family alone. Summation should give both
the specified trace and vanishing on the appropriate kernel.

## Origin and scope

The model is J.-L. Waldspurger, *La formule des traces locale tordue*,
arXiv:1205.1100v2 (`waldspurger-2012-formule-traces-locale-tordue`, SHA-256
`1b9968515769449494c58d418cd3ddf79bbeed48f2b8b4ff02d2de8d81abc89d`).
See §1.7 pp. 13–14 for lattice frequencies, §§3.1–3.3 pp. 48–50 for the
order of the tests and the four basis indices, the corollary in §3.24
p. 93 for the individual constant, §§3.25–3.26 pp. 93–98 for the products
and matrix contractions, and §5.4(ii) pp. 125–126 for the descent motivation.
The indices $i,j$ can each encode two basis vectors from §3.3(1).

These are sufficient conditions adapted to the rational charts. In
particular the compactness required here is on the quotient by the fixed
center. The cutoff of §3.1 is compact modulo the full split center, so its
use here would also require controlling the moving central directions.
The individual continuous integrands, factorization into scalar families
at every parameter, single-family face limit and componentwise vanishing
are explicit additional obligations. The implication does not establish
those hypotheses.
