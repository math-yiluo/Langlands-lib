# Weighted products of local transfers on stable orbital germs

The formula of Mœglin–Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 2, VII.5.9, pp. 831–832, sums products of local transfers
with a component index and local factors. The final step of VII.9.7,
p. 932, uses the distinguished rational class as in vol. 1, III.7.7,
p. 408. `NonstandardBranchSumStatement` treats the resulting linear maps
on tensor products over the finite set of places.

For a comparison \(D\), `Germs` specifies local nilpotent parameters on
both sides with common values on corresponding rows. Let \(H_v\) be the
first stable orbital germ quotient at \(v\) and \(H=\bigotimes_v H_v\).
`pure` sends a family of first tests to the tensor of their classes. Under
the local comparison hypotheses the first nilpotent tensor space embeds
linearly in the algebraic dual of \(H\), with pairing on `pure` given by
product evaluation.

A `BranchSum` gives the local systems of `NonstandardLocalLift`, with
auxiliary quotients \(I_v\), local indices \(Y_v\), distinguished indices
\(b_v\) and transfers \(T_{v,y_v}:I_v\to H_v\). Its `total` map from
\(\bigotimes_v I_v\) to \(H\) is
\[
 \sum_{y\in\prod_v Y_v}
 \frac{\prod_v\delta_v(y_v)}{\operatorname{degree}(y)}
 \bigotimes_v T_{v,y_v}.
\]
The component indices are positive integers, with the distinguished
index equal to the product of the orders of the local acting groups.
The local factors are nonzero complex numbers. These data model the
index and transfer factors of the formula, whose geometric identification
is a separate issue.

If every acting group is trivial and the local separation conditions
hold, the distinguished weight is \(\prod_v\delta_v(b_v)\). The total map
has a linear section on which every nondistinguished tensor product of
transfers vanishes. This conclusion concerns the displayed sum, conditional
on the local hypotheses. Applying it to descended tests also requires their
stable orbital germs to satisfy the transfer formula.
