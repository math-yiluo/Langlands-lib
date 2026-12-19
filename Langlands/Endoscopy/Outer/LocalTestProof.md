# Matching group tests on the negative orthogonal component

`Langlands.Endoscopy.Outer.localTest` proves
[`LocalTestStatement`](LocalTestStatement.md). Given the stated analytic
inputs, a single triple of Schwartz–Bruhat tests realizes the three arrays
of full traces $u,v,w$. The source test vanishes on the identity component.

## From the split ray to one Lie tensor

Apply [`pinnedPhase`](PinnedPhaseProof.md) to the factor evaluations and
split orbital formulas in `SplitComparison`, using the three germ laws
from `LieTransfer`. This gives leading value one for all three families
at the same split parameter. Together with the two stable limits, the
finite tensor-sum transfer and the intersection rule for the spectral
cutoffs, these values let [`pureTransfer`](PureTransferProof.md) produce
three Lie tests. They match at every regular Lie pair. Each has chosen
regular nilpotent integral one and all its other nilpotent integrals zero.

## The descent normalizations

For depth $m$ put $q_m=\lVert\varpi^{2m}\rVert$, viewed in $\mathbb C$.
The scale formulas in `Calculus` give
$$
 D.\mathrm{scale}(m)=(q_m^{a+b})^{-1}
   =(q_m^a)^{-1}(q_m^b)^{-1}
   =E.\mathrm{scale}(m)\,G.\mathrm{scale}(m).
$$
The middle equality uses addition of exponents and inversion of a product.
The Jacobians in `LocalLifts` are $d_D=(\lVert 2\rVert^{a+b})^{-1}$ and
$d_E=d_G=1$. Consequently the given regular coefficients are exactly
$d_D u_j$, $d_E v_j$ and $d_G w_j$ on the respective families.

Apply [`descent`](DescentProof.md) with the isolating tensor, inverse
Fourier compatibility, the three chart laws, the inside and outside
formulas for the common coordinate map, and these scale and expansion
identities. Use $f(x)=0$ for every $x\in L.\mathrm{identity}$ as the
support condition, supplied eventually by `LocalLifts`. Descent cancels
the nonzero Jacobians and yields one triple $f,h,k$ satisfying this
support condition, chart matching and all the prescribed `evaluates`
identities simultaneously.

Finally, at each regular group pair $t$, the three orbital identities
in `LocalLifts` convert chart matching into
$$
 O.\mathrm{twisted}(t,f)
   =O.\mathrm{positive}(t,h)\,O.\mathrm{negative}(t,k).
$$
This is `O.Matches f h k` for the same tests. The proof uses the analytic
laws directly and does not need to derive them from the geometric support
or exponential chart assumptions.
