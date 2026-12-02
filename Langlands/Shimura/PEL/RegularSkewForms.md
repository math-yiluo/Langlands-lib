# Alternating forms on a regular PEL module

Let `ψ` be a nondegenerate alternating form on the left regular module of
`A` over a field `k`. The left adjoint is `τ` and the right adjoint is `σ`.
`regularFormTwist ψ s` is the form `(x, y) ↦ ψ(x s, y)` for a unit `s` of `A`.
It is nondegenerate and has the same left adjoint as `ψ`. Alternation forces
`σ(s) = s`. A unit fixed by `σ` gives an alternating twist when `2 ≠ 0` in `k`.

`existsUnique_regularFormTwist` classifies the nondegenerate alternating forms
with left adjoint `τ` when `A` is finite dimensional over `k`. The two
nondegenerate forms identify `A` with its linear dual. Composing these
identifications yields an invertible linear map on `A`. The common left
adjoint and nondegeneracy imply that it commutes with the left action, so
`selfEquivUnit` realizes it as right multiplication by a unit. The alternating
form identity gives symmetry of the unit for `σ`. Its effect on the first
entry `1` determines it by nondegeneracy.

`regularFormTwist_similitude_iff` expresses the pullback of a twisted form
under right multiplication by `g`. Moving the second-factor `g` to the
first entry replaces `s` by `g s σ(g)`. Matching the form with multiplier `c`
therefore amounts to the equation `g s σ(g) = t c` for the two twist units.
On the Library's Harris regular module the reference form can be taken to be
`harrisHodgePELForm`, with right adjoint the original Harris involution.

This is the regular-module description of the form data used in R. E.
Kottwitz, *Points on Some Shimura Varieties over Finite Fields*, §8, printed
pp. 398–400 (PDF pp. 26–28). The local-to-global comparison there varies
nondegenerate skew forms on the underlying module, and the central twists
on p. 400 modify that form while retaining the module. Literature ID
`kottwitz-1992-points-shimura-finite-fields`, SHA-256
`c7cede3d0a5e201068e6100acbb3832adb67767d69248ec65458e7cc74ee46f1`.
