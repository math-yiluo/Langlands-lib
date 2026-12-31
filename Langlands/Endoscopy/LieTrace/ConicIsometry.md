# The invariant pairing and inner actions

The exponential and weight descriptions in `InnerGerm` suffice to show
that each indicated transformation preserves a Lie-invariant bilinear
form $\beta$, after shrinking the neighborhood of the exponential parameter.
The proof uses only the prescribed values of the maps. In particular no
algebraic group realizing them is needed.

## Exponentials

Equip the Lie algebra with a norm from finite basis coordinates, keeping its
module topology as in `LieKernel.CartanSliceChartProof`. The field norm is
`LocalGalois.localNormedField`. For $x$ near zero, $D=\operatorname{ad}(x)$
lies in the ball of convergence of the exponential in the algebra of
continuous endomorphisms, by continuity and `exponentialPositiveRadius`.
Evaluation of the operator series on a vector gives the series in
`InnerGerm`. Uniqueness of its sum identifies the given map with $\exp D$.

By Lie invariance, induction gives
$\beta(D^n y,u)=\beta(y,(-D)^n u)$. Applying the continuous linear
functionals in the two slots to the exponential series gives
$\beta(\exp(D)y,u)=\beta(y,\exp(-D)u)$. Setting $u=\exp(D)z$ and using
the product formula for the two commuting exponentials proves
`inner_preserves`.

## Triple actions and Fourier transformation

For a rational triple, `LieKernel.CartanSaturation.triple_weight_span`
with `LieTrace.integralSl2Weights` gives a spanning family of integral
weight spaces. If $x,w$ have weights $i,j$, then
$(i+j)\beta(x,w)=0$ by Lie invariance. The multiplier on the pairing
is $t^{i+j}$, which equals one when the pairing can be nonzero. Induction
on the sums of weight spaces in both variables proves `triple_preserves`.

For an isometry $g$ of a nondegenerate form,
`UnitConjugation.det_mul_self_of_preserves` gives $(\det g)^2=1$. The
positive Haar modulus of this determinant is one. Hence
`map_linearEquiv_addHaar` gives invariance of every additive Haar measure.
The change of variables $x\mapsto gx$ in the defining integral for
`pairingFourierSB` proves `fourier_action` for any test functions related
by pullback. This is the same integral argument as in
`Tempered.ChartFourierProof`, here with the Haar condition deduced from
the pairing.
