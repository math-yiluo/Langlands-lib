# Affine pullback of unramified parameter functions

For finite index sets and a function `f : κ → ι`, consider the map of complex
exponents `t ↦ (t (f j) + v j)ⱼ`. It includes the parameter map in the refinement
step of Mœglin–Waldspurger, with `f` taking each refined block to its outer block
and `v` the prescribed inner exponents.

The coordinate product sends a tuple of multiplicative arguments to the
products over the fibers of `f`. It sends the common norm kernel into the
common norm kernel. `affineParameterPoint` precomposes a character with this
product and multiplies by the character of `v`. In
`affineParameterPoint_parameterPoint`, regrouping over the fibers implements
the repetition of parameters, and multiplication of spectral parameters
implements addition of exponents.

An evaluation generator of the regular algebra pulls back to evaluation at
the corresponding coordinate product, multiplied by a fixed scalar.
`regularFunctionAffinePullback` uses this on generators to obtain preservation
of the regular algebra. `isPolynomialOperatorOn_affinePullback` applies it to
each coefficient in the finite expansion of the operator on a fixed input.

`RationalFamily.affinePullback` pulls back the denominator and composes the
numerators with the given intertwining maps. The assumed regular point on the
affine image gives a nonvanishing denominator for the new presentation. The
fixed maps on compact charts preserve finite polynomial expansions and
intertwine compact restriction with the maps on the induced representations.
The evaluation formula for the denominator then gives the formula for the
transported values.

[Mœglin–Waldspurger, p. 639](https://numdam.org/item/ASENS_1989_4_22_4_605_0/)
