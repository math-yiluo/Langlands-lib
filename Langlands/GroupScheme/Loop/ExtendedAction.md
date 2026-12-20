# The local action over an extension of the ground field

For Ngô §3.5.1 let $k_v$ and $k'$ be extensions of $k$. A parameter $d$
on the extended disc has coefficient ring $k_v[[t]]\otimes_k k'$. The
map `probe` sends this ring into $(k_v\otimes_k k')[[t]]$ by extending
series coefficients and sending $k'$ to constants.
`DiscScalars.extendedAction` first pulls $d$ along this map of discs and
then evaluates the local Picard action on the $k'$-algebra tests $R$ by
using $k_v\otimes_k R$ as a $k_v\otimes_k k'$-algebra. Thus the test
disc has ring $(k_v\otimes_k R)[[t]]$.

For an original parameter $x$ let `baseParameter` be its pullback to the
extended disc. Suppose the section orbit lies in the comparison open.
At this parameter `baseIso` gives an equivariant isomorphism to the
base change to $k'$ of the original action after Weil restriction from
$k_v$ to $k$. Indeed, the composite through `probe` is coefficient
extension. Apply `DiscScalars.actionIso` on the tensor product tests,
then `testsIso` to identify the resulting underlying $k_v$-algebras.

`compareExtended` takes an equivariant comparison between the two
parameters on the power series disc over $k_v\otimes_k k'$. It restricts
the inverse to the tensor product tests and composes with `baseIso`.
This gives the orientation from the action at $d$ to the base change
of the action at $x$ used in the approximation assertion.
