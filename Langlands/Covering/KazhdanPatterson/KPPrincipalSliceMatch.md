# Simultaneous test transfer on a conjugation slice

Let $B$ be a subalgebra of $A$ over a field. Let $U\subseteq B$ be invariant
under $H=B^\times$, and let $\Omega$ be its conjugation saturation under
$G=A^\times$. Write $j:H\to G$ for inclusion. `KPPrincipalSliceMatch` relates
tests $f$ on $A$ and $b$ on $B$ through a common Schwartz–Bruhat test $a$ on
$G\times U$. On $U$ the required equations are

$$
f(gyg^{-1})=\int_H a(gh,h^{-1}yh)\,dh,\qquad
b(y)=\int_G a(g,y)\,dg,
$$

where $gh$ means $g j(h)$. The second equation uses `Distribution.partialApplyFst`.

For Hausdorff $A$ and topological rings $A,B$, suppose $G$ and $U$ are locally
compact and totally disconnected, the unit groups have Borel structures with
Haar measures, $B$ is closed, and $U,\Omega$ are clopen. Assume the slice
conjugation map is open and every element transporting one point of $U$ to
another belongs to $B$ as an algebra element. `kpPrincipalSliceMatch_both`
gives a match for any prescribed test on either side, with the other test
supported in the corresponding clopen region. For prescribed $f$ it lifts the
restriction to $\Omega$ by `exists_lieSlicePrincipalAveraging` and extends the
second average by zero. For prescribed $b$ it tensors the restriction to $U$
with a test of integral one on $G$, formed by normalizing the characteristic
function of a compact clopen neighborhood. The extension by zero of the first
average then supplies $f$.

`KPPrincipalSliceMatch.orbital` gives the unnormalized orbital integral equality
for a matched pair at each $x\in U$ when $U$ is open. It assumes second countable
locally compact unit groups, inversion invariance of the ambient Haar measure,
compatible Borel quotient measures and two-sided stabilizer Haar measures
agreeing after mapping into $G$, with the ambient stabilizer measure regular.
Convergence on the slice implies integrability of the matched ambient orbital
integrand and equality of the integrals. The proof adapts
`fixedQuotientSliceTransfer_of_principalAveraging` by using the common product
test before fixing any stabilizers. The slice orbit map lands in $U$, so
extension by zero gives convergence for every test there. The first equation
is the fiber identity of `SchwartzBruhat.principalOrbitIntegral_eq` and the
second identifies the resulting integral.
