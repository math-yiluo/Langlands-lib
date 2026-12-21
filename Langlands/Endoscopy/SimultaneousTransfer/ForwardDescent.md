# Forward matching by local descent

`LocalMatching.ForwardDescent` gives a sufficient criterion for local matching,
including at singular values of the parameter. The model for the local sum is
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
I.4.12 (5)–(9), pp. 98–100. There (9) describes a cuspidal transfer after
descent. The criterion below is a separate calculation on tests. Its hypotheses
must be established on the spaces where it is used.

Let $B_i$ be the local families of tests. On each one assume the standard and
nonstandard local matching and source orbital descent of
[the composite formula](CompositeRows.md). Write $r_{ij}$ for the resulting
finite coefficient vectors in ambient source coordinates. Assume a linear
descent from the stable quotient to $\prod_i B_i.Q$ whose range contains all
invariants for a finite group $H$ acting on this product.

For each nearby ambient matching row $p$, an expansion assigns to $h\in H$ a
scaled regular evaluation $e_h(x)=c_h\,\mathrm{ev}_{j_h}(x_{i_h})$. Assume
that $e_1$ after stable descent gives evaluation at $p$, and that
$e_1(hx)=e_h(x)$. The coefficient comparison is

$$\left[|H|^{-1}\sum_{h\in H} c_h r_{i_h j_h}\right]
   = [\mathrm{coeff}(p)]$$

in the [formal orbital quotient](OrbitRelations.md). Comparing the average
allows terms to combine across different translates.

For a source test, choose all local matches and form the tuple of their
classes. Its average is invariant, so it lifts to a stable class. Choose a
test representing that lift. For every covered row, expansion of the average
and local matching express its evaluation by the left hand row. Coherence
of the source measures permits passage to the right hand row. The same test
works on the entire neighborhood.

`Parameters.germs_of_covered` allows either this argument or
[regular interpolation](RegularForward.md) by sections or compact
representatives at each center. It uses the
matching sum and covariance theorems, with stable local constancy as an input.
On a zero-dimensional parameter space `Parameters.solutions` supplies the
local data used for [clopen patching](SingleTransfer.md).
