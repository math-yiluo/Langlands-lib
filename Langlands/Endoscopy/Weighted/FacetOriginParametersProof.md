# Tame parameters on shifted reduction fibres

The proof of `TameParametersStatement` in `FacetOriginFibre` uses
`CommutativeAlgebra.separableSectionDivisibility` and
`CommutativeAlgebra.henselianParameters`. The first gives a test for extending
regular functions to the integral model. The second selects coordinates
on a residue class from functions that detect its tangent directions.

## Detecting tangents at a section

Write $O$ for the valuation ring of the separable closure, $\mathfrak m$
for its maximal ideal and $H$ for the point of the shift. Allow a left
translation by a point $a$ defined over the tame field. The map on generic
points of sections is then $p\mapsto aH^{-1}pH$. For this step assume
that $H(a^{-1}\sigma(a))H^{-1}$ is integral for every $\sigma$.

Take a dual number point over a section $s$ whose infinitesimal
coefficients on all functions with tame realizations lie in $\mathfrak m$.
The lemma `translated_tangent` writes it as the right translate by $s$
of an integral Lie vector $W$. The character and adjoint tests
(`character_small` and `adjoint_small`) use section divisibility to
extend the requisite regular functions. Applied to $W$, they give
vanishing modulo $\mathfrak m$ of the character differentials and of
the brackets with integral test vectors in the chart.

The image of $W$ lies in the chart lattice. Under the good prime and
rank hypotheses, `detects_tangent` therefore writes that image as $dZ$
with $d\in\mathfrak m$ and $Z$ still in the lattice. In `tangent_divisible`
we lift $Z$ to the model by the lattice equality and use injectivity
of the generic Lie map to obtain the same factorization for $W$.
Now `small_translated_tangent` puts every infinitesimal coefficient in
$\mathfrak m$. This proves `parameter_detection`.

## Passing to the fibre

If the translated fibre is Galois stable, `displacement` gives precisely
the integrality condition on $H(a^{-1}\sigma(a))H^{-1}$ used above.
The lemma `translated_of_detection` identifies this fibre with the image
of a residue class of sections. It applies Henselian coordinate selection,
centers the coordinates by unramified lifts and uses the estimates for
regular functions and their linear terms to obtain `TameParameters`.
This proves `tameParameters_left`.

For $a=1$ every displacement is the identity. Hence `tameParameters`
applies to every shifted reduction fibre without requiring stability.
Specializing it to the data of `TameParametersStatement` gives
`tameParametersStatement`.
