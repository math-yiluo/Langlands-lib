# A Levi test for the weighted integral near an equisingular class

`EquisingularSlicesStatement` gives a sufficient criterion for the
diagonal identity used in Mœglin–Waldspurger, *Stabilisation de la formule
des traces tordue*, vol. 1, II.4.5(1)–(3), pp. 304–305. The criterion is
derived from the integral in the equisingular case of II.1.2, pp. 185–186.
It addresses the specialization to the hyperspecial unit of the
simplification in II.2.3(1), p. 263.

## Integrating in two stages

Write $R$ for the ambient ordinary form, $K$ for its compact open subgroup,
$\widetilde K$ for its coset, $O$ for the presentation of the Levi
orbital quotient, and $\iota$ for the given map on points. `LeviSlices`
uses a subgroup $M$ identified with the acting group of $O$. The action
of $m$ there corresponds to $x\mapsto m\iota(x)m^{-1}$. Let
$$
 f_g(x)=1_{\widetilde K}(g^{-1}\iota(x)g).
$$
These functions are supplied as Schwartz–Bruhat tests. Write $[f_g]$
for their images under `O.test`. The quotient measure $d\nu$ on
$M\backslash G$ is compatible with the ambient Haar measure and the
Levi Haar measure giving $K\cap M$ mass one. The integrand is
$$
 I_\tau(g)=\omega(g)v_M^G(g)\,\tau([f_g]),
$$
with `twistedWeight` computed from the given heights. Its left $M$ and
right $K$ invariance is the first assertion. The character is trivial on
$K$, the weight is bi-invariant in these directions, and pullback by the
inverse Levi action introduces $\omega(m)^{-1}$ on the orbital quotient.

## Local hypotheses and conclusions

`AtClass c` requires a compact subset of $G$ meeting the left $M$-coset
of every conjugator taking a point in a nearby fiber into $\widetilde K$.
It also requires the factor $d(y)$ to be constant near $c$ and the local
dual at each nearby $y$ to be spanned by distributions satisfying the
integrable quotient formula
$$
 R.r(\tau)=d(y)\int_{M\backslash G} I_\tau(g)\,d\nu(g).
$$
Here $d$ is intended as the square root of the relative discriminant.
The quotient formula is the input expected by integrating first along
$M_\gamma\backslash M$ in II.1.2. The criterion does not prove this
disintegration, the identification of $d$, or compactness modulo $M$
from geometric equisingularity.

`EquisingularTestStatement` asks for one finite set $P$ of double cosets
covering all contributions on a neighborhood of $c$ and the single test
$$
 d(c)\sum_{b\in P}\nu(Mg_bK)\,\omega(g_b)v_M^G(g_b)[f_{g_b}].
$$
Here $g_b$ is the chosen representative and the volume is taken on the
left quotient. Evaluation on this test must give $R.r$ on every nearby
local dual. The compact bound permits a finite cover by right $K$-cosets.
The fiber support condition kills a test whose conjugated unit misses
the fiber.

`EquisingularDiagonalStatement` then asks for equality on nearby regular
evaluations before and after applying any ordinary germ at $c$. The one
test suffices for testwise agreement. This gives a `LeviGerms` expansion
with vanishing off-diagonal terms. The identity uses the reduced expansion
at the equisingular support and makes no assertion about the individual
higher germs at other supports.
