# The transported integral lattice in the Betti frame of the Harris CM level

Harris–Taylor, *The Geometry and Cohomology of Some Simple Shimura Varieties*,
§III.2, pp. 94–95, builds the finite-level coefficient sheaves from a lattice
in the λ-adic coefficient space that is stable under the compact level.
Kottwitz, *On the λ-adic Representations Associated to Some Simple Shimura
Varieties*, Invent. Math. 108 (1992), p. 655, attaches to a rational
representation a local system of vector spaces on the complex points of the
Shimura variety, together with its λ-adic versions. This module places the
integral lattice `harrisLattice ρ p Kf` in the Betti frame of the Harris CM
level. Here `Kf` is the ordinary compact level
`CompactOpenLevel.inverseOpposite U.obj`. The complex points
`Sh_U(ℂ) = cmHarrisComplexPoints D C U` form a double quotient of
`C.Domain × Gf`, where `Gf` is the group of finite-adelic points. A point of
`Sh_U(ℂ)` is therefore represented by a pair `(x, g)` of an archimedean point
`x : C.Domain` and a finite-adelic point `g`. For `k` in `Kf`, the pairs
`(x, g k)` and `(x, g)` represent the same point.

## Transported lattice

`cmHarrisBettiLattice D ρ p U g` is the image of the fixed lattice under the
coefficient action `ρ.harrisAdelic p g`, and
`cmHarrisBettiLatticeFrame D ρ p U g` is the resulting linear equivalence
from the fixed lattice over the coefficient integers
`HarrisCoefficientIntegers K p`. The lattice depends only on the coset `g Kf`
(`cmHarrisBettiLattice_mul_level`), because the fixed lattice is stable under
the compact level. Left multiplication by `a` transports it by the action of
`a` (`cmHarrisBettiLattice_left_mul`). On a pure tensor `b ⊗ w`, the action of
the finite-adelic diagonal image of a rational similitude `γ` is
`b ⊗ cmHarrisRationalAction D ρ γ w` (`cmHarrisBettiLattice_diagonal_tmul`).
When `b = h a k` with `k` in the compact level and a Betti value at `b` equals
the action of `h` on a value at `a`, the relative coordinate at `b` is the
inverse level transporter `(harrisLatticeAction ρ p Kf).ρ k⁻¹` applied to the
relative coordinate at `a` (`cmHarrisBettiLatticeFrame_symm_mul`).

## Integral Betti-frame sections

For a set `O` of complex points, `cmHarrisAdicBettiLocalSections D C ρ p U O`
consists of the locally constant functions on the preimage of `O` in
`C.Domain × Gf` with values in the extended coefficient space. Such a function
satisfies `f y = act (diagonal γ) (f x)` whenever `y` is obtained from `x` by
a rational similitude `γ` acting on both coordinates and a right level element
`k`. `cmHarrisIntegralBettiLocalSections` adds the condition that the value at
`(x, g)` lies in `cmHarrisBettiLattice D ρ p U g`.
`cmHarrisIntegralBettiLocalSectionsRestrict` restricts these sections to a
smaller set of complex points.

`cmHarrisIntegralBettiRelativeValue` moves the value back to the fixed lattice.
In this relative coordinate the rational left action cancels, and a right
level element `k` acts by the inverse transporter `k⁻¹`
(`cmHarrisIntegralBettiRelativeValue_equivariant`).

## Local constancy of reductions

`cmHarrisIntegralBettiRelativeReduction D C ρ p U O m j s` is the image of the
relative value in the scalar-power quotient
`(harrisTorsionAction ρ p Kf m j).V`, that is `Λ / m^j Λ`. This is defined for
every `m`. For `m = 0` and `j ≥ 1` the quotient is the whole lattice. For
`m ≠ 0` the quotient is finite (`harrisTorsionAction_finite`), and the
reduction is locally constant
(`isLocallyConstant_cmHarrisIntegralBettiRelativeReduction`). The proof
intersects a neighbourhood on which the Betti value of `s` is constant with
the preimage of the open right coset of the congruence kernel
`harrisCongruenceKernel ρ p Kf m j`. On that intersection the relative values
differ by the inverse of a kernel element. That element acts trivially on the
reduction.
