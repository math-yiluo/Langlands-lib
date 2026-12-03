# Holomorphic division by affine hyperplane factors

Let `ℓ` be a nonzero continuous complex linear form on a finite-dimensional complex
normed space. If a holomorphic map into a complex Banach space vanishes on `ℓ x = c`
in its open holomorphy domain, it has a holomorphic quotient by `ℓ x - c`. The quotient
is defined using the directional derivative on the hyperplane in a direction `v`
with `ℓ v = 1`.

Near a point of the hyperplane, the proof uses the lines `x + t • v`. At each nearby
`x`, the affine factor vanishes at `t = c - ℓ x`. The divided slope of the numerator at that
root extends the quotient to a disk around `t = 0`. Its value at the centre is the
circle average of the quotient along the boundary. The circle stays inside the domain
and avoids the moving root for all nearby `x`. Holomorphic dependence of that circle
integral on `x` establishes joint holomorphy.

For a finite family of hyperplanes, assume each form `ℓᵢ` is nonzero. For
every ordered pair of distinct indices `i, j`, assume there is a vector
`w` with `ℓᵢ w = 1` and `ℓⱼ w = 0`. This condition makes division preserve
vanishing on the other hyperplanes. At an intersection of the first and
second hyperplanes, restrict the quotient to a line in the second
hyperplane along such a direction. The quotient vanishes at nearby points
off the first hyperplane, and continuity gives zero at the intersection.
Induction over the finite family gives division by the product.

Mœglin–Waldspurger use division by the coordinate equality factors in the proof of the
principal lemma in §III.2, pp. 655–656 (PDF pp. 52–53), of *Le spectre résiduel de GL(n)*,
Ann. Sci. École Norm. Sup. 22 (1989), 605–674. `moeglin-waldspurger-1989-residual-spectrum`,
SHA-256 `a46e3549d05d2cd39f396ef326840f4484f3935ff3daa17e6339091962de9e94`.
