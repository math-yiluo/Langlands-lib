# Evaluating the four terms on an aligned fibre

`alignedThird` takes the fixed dual point from existence of a classical
$\Delta_{III_1}$ value. Because the torus point maps to $\gamma_G$, the
identity in the simply connected cover conjugates the two images over the
separable closure. Naturality of extension of coefficients verifies this
equality. Its constant cocycle represents the identity of first cohomology.
By `TorusDualityStatement` the fixed point pairs with this class by one.
`DeltaIIIOneValueEqStatement` identifies that value with the chosen value,
using the centralizer condition.

`fibreComparison` proves `FibreComparisonStatement`. By `IsQuasiSplitChoice`
the image of $s_T$ is the element of $D'$, which is $s^{-1}$ by
`IsInverseDatum`. The centralizer condition comes from the Weil centralizer
premise, so `alignedThird` gives $\Delta_{III_1}=1$.
The classical definition of $\Delta_{III_2}$ supplies a witnessing cocycle
for its chosen value. Pull back its paired character from the abelianization
to get $\eta_3$. Apply `ChoicePinningStatement` to obtain $E$, $P$ and
$\theta$, with $P(x)^{-1}\theta(x)=\Delta_I\Delta_{II}$ for every $x$ above
$t$. The four terms of `pinnedWithoutIV` now give
$$
\Delta=P(x)^{-1}\theta(x)\eta_3(t)
$$
for every $x$ above $t$.

`primeLaw` transports genuineness to the isomorphic root model. Evaluate
the auxiliary character of `IsToralComparison` at the auxiliary kernel to
obtain $\nu|_Z=\lambda_1^{-1}$, and use multiplicativity to translate
by $Z$. Finally choose a lift in the root extension of the image of each
auxiliary point. The auxiliary prime formula evaluated there equals
$\Delta\nu(y)$ by the four-term evaluation. The toral comparison then
identifies this with the cover factor times the comparing character for
every compatible pair.
