# The two-block spherical constant term under cyclic induction

`SphericalConstantTermCyclicInductionAt F E hG hH` relates the
normalized two-block constant terms of a spherical test and of its
image under the unramified induction Hecke map. Here `F` and `E` are
`p`-adic fields in independent universes. The standard two-block shapes
`succBlockShape mG hG` of `GL_{rG+1}(F)` and `succBlockShape mH hH` of
`GL_{rH+1}(E)` have block sizes in the ratio `d`:
`rG + 1 = (rH + 1) d` and `mG i + 1 = (mH i + 1) d` for both blocks.

The statement fixes additive Haar measures `dxG` and `dxH` on the two
rectangular radical coordinate spaces, each giving the integral
rectangle mass one. It also fixes ℂ-algebra maps `b`, `b₀`, `b₁` with
the induction Satake property `IsUnramifiedInductionHeckeHom` of degree
`d`, for the ambient groups and for each pair of blocks. Suppose a
spherical test `φ` on `GL_{rG+1}(F)` has a normalized constant term

`δ^{1/2}(L) ∫ φ(parabolicPoint hG (L, x)) dxG(x) = ∑ j, α j (L 0) · β j (L 1)`

for every Levi element `L`, with finitely many spherical functions `α j`
and `β j` on the two blocks. Then for every Levi element `L` of the
smaller group,

`δ^{1/2}(L) ∫ (b φ)(parabolicPoint hH (L, x)) dxH(x) = ∑ j, b₀ (α j) (L 0) · b₁ (β j) (L 1)`.

The theorem `sphericalConstantTerm_cyclicInduction` proves it.

## Proof

`exists_twoBlock_sphericalConstantTerm_expansion` gives some finite
expansion `∑ j, f₀ j (L 0) · f₁ j (L 1)` of the normalized constant term
of `b φ`. It remains to show that this function on the Levi equals the
asserted sum.

Two finite sums of products of spherical functions on the two blocks
agree pointwise once all their Satake evaluations agree. Satake
separation on one block, and then on the other, proves this.

Fix Satake parameters `t₀` and `t₁` for the two smaller blocks.
`exists_expandedEulerPolynomial` gives parameters `z₀` and `z₁` for the
large blocks whose Euler polynomials are the expansions in `X ^ d` of
those of `t₀` and `t₁`. Concatenating the parameters of the two blocks
multiplies their Euler polynomials, and `Polynomial.expand` is
multiplicative. So the concatenation `z` on `GL_{rG+1}(F)` corresponds
under `b` to the concatenation `t` on `GL_{rH+1}(E)`.
`satakeCharacter_eq_sum_of_twoBlock_constantTerm` computes the Satake
character at `z` of `φ` as `∑ j, ω₀(α j) ω₁(β j)`, with the block
characters at `z₀` and `z₁`. It computes the character at `t` of `b φ`
by the expansion `f₀`, `f₁`. The ambient induction property equates the
two left-hand sides. The block properties of `b₀` and `b₁` then turn
each term `ω₀(α j) ω₁(β j)` into the evaluation of `b₀ (α j)` and
`b₁ (β j)` at `t₀` and `t₁`.

## Source

This is the compatibility `(b f)^Q = b(f^P)` of normalized constant
terms with the induction map used in the parabolic descent of
Waldspurger, *Sur les intégrales orbitales tordues pour les groupes
linéaires : un lemme fondamental*, Canad. J. Math. 43 (1991), VIII.5,
p. 895, here for two-block Levi subgroups. The induction map is the
Satake substitution of II.3, p. 857. Henniart–Herb, *Automorphic
induction for GL(n) (over local nonarchimedean fields)*, Duke Math. J.
78 (1995), 7.8, pp. 169–170, uses the same Hecke map at inert places.
