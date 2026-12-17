# The nonsingleton step of classical packet induction

`ClassicalStepStatement` is the induction step of Corollary D.1.3 of
Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining
relations and co-tempered A-packets*, arXiv:2410.13504v3, pp. 180–181,
with the regular comparison of D.3, pp. 182–188. The statement concerns
a packet of size greater than one over a nonarchimedean field.

Assume the block parameter is tempered and character twists preserve
both dimensions in `TwistDimensions`. For every connected sign with
nonzero full class, supply a split with the following properties.

* There is a normalized `Comparison`, including the realizations of
  matching tests and individual character evaluations.
* The spectral ECR2 holds for finite sums of tensors of every length.
* For each factor, if its standard dimension is strictly smaller and
  its blocks are tempered, D.1.1 holds for its packet at every
  Whittaker datum.

Then D.1.1 holds on the original connected packet at the specified
datum. The sign presentation gives a lift for each nonidentity class.
Both factors are smaller by the split calculation in `Generic.Descent`.
Strong genericity on their product comes from the external tensor
product calculation. The two stable weights at the identity are one.
Thus the connected character relation for sums of tensors supplies the
matching identity in the regular comparison. The resulting sum over
generic members is one off the identity, as required by the finite
component argument.

The descent uses the standard dimension of **each** factor. It does
not assume that the size of the product packet decreases. The
singleton case and the construction of the comparison data are
separate from this implication.
