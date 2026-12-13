# Differentiating paired profiles

The module works on `E × ℝ` for an arbitrary real normed space `E`.
It gives the calculus behind the passage from a rank-one jump of values
to the derivative relation in Bouaziz, *Intégrales orbitales sur les
groupes de Lie réductifs* (1994), §3.2, condition I3, printed p. 580.
The following finite-order formulation and its proof are internal.

`Jump.Paired n F S` means that three functions `A,D,B` of class `Cⁿ`
at zero give the following local formulas.

* For `t < 0`, `F(Y,t) = A(Y,t)`.
* For `t > 0`, `F(Y,t) = A(Y,t) + D(Y,t²) + t B(Y,t²)`.
* For all small `(Y,t)`, `S(Y,t) = D(Y,−t²) − i t B(Y,−t²)`.

The value of `F` on the wall is unrestricted. In `paired_of_profiles`
the initial odd coefficient `B` vanishes. The split formula is initially
assumed only off the wall. Smoothness of `S` at zero and the finite-order
regularity of `D` imply continuity at all sufficiently near points.
Approaching each nearby `(Y,0)` through positive `t` gives the missing
values of `S`.

`Paired.step` differentiates `F` along `(z,a)` and applies
`∂(z,0) + i a ∂(0,1)` to `S`. This lowers the order from `n+1` to `n`.
The new common term is the derivative of `A` along `(z,a)`. Writing
`s` for the last argument of `D,B`, the new coefficients are

* `D₁ = ∂(z,0)D + a(B + 2s ∂(0,1)B)`,
* `B₁ = ∂(z,0)B + 2a ∂(0,1)D`.

The chain rule along a line gives the two expressions, using `s = t²`
on one side and `s = −t²` on the other. The factor `−i` on the split
odd term compensates for `i` in the operator. Local equality on each
open half suffices for differentiation of `F`.

Finally `Paired.limits` uses continuity at order zero. Along `(0,t)`
the right limit is `A(0) + D(0)` and the left limit is `A(0)`. Their
difference is `S(0)`.
