# The imaginary character of the residual split plane

Let the cuts $c$ of the split special orthogonal group in dimension
$2m+2$ end at $m$. Write $u(g)$ for the diagonal entry of a Levi element
at `mid m`. This is the determinant of the last GL block in the completed
chart by `planeProductEquiv_det`. The character twist in AGIKMS §1.7 can
therefore be computed for this split direction using the product factors
of §2.5. The formulas below are derived in those coordinates.

For $t$ real, `planeWeight` gives $t$ on `planeEnd` and zero on all
other blocks. `realPlaneTwist` and `complexPlaneTwist` use this weight in
`permuteProduct`, with identity permutation and no duality or field
automorphism. On the original Hilbert space the two `_action` theorems
give, for every Levi element $g$ and vector $v$,

$$
 \pi_t(g)v =
 \begin{cases}
 |u(g)|^{it}\,\pi(g)v & (\mathbb R),\\
 \|u(g)\|^{2it}\,\pi(g)v & (\mathbb C).
 \end{cases}
$$

The proof applies `permuteProduct_action` in completed coordinates,
uses the real or complex determinant character, and reduces the product
to its single potentially nontrivial factor. In particular the complex
formula uses the normalized absolute value.

Given a product parameter for the original representation, the two
`_parameter` theorems produce a product parameter for the twisted one
and a bounded assembled parameter in `wingLevel c`. Over the reals the
new matrices are chosen by `IsRealProductParameter.permute`. Over the
complex numbers the new lists are exactly the shifts by `planeWeight`.
For either field let $A(w)$ be `wingMatrix` on the original GL parameter
values and let $r$ be the normalized Weil norm of $w$. The assembled
value after twisting is

$$
  \operatorname{wingMatrix}(\operatorname{planePower}(c,t,r))\,A(w).
$$

Here `planePower` inserts $r^{it}$ on the last GL coordinate and the
identity on all other GL coordinates. `wingMatrix` includes the paired
inverse transpose. The proof compares every GL matrix using the real
signed image or `glParameter_shiftCharacters`, then uses multiplicativity
of `wingMatrix`. The central multiplier commutes with the whole image of
the GL product by `planePower_commute`. Boundedness follows from
`realWingParameter` or `complexWingParameter` applied to the new data.
The input product parameters can be obtained from the temperedness
hypotheses of `ArchimedeanPlaneProduct`.
