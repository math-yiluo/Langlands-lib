# The norm-one locus of an integral finite adelic zeta test

Godement and Jacquet, *Zeta Functions of Simple Algebras*, LNM 260
(1972), proof of Corollary 13.8, printed pp. 180–181, build global zeta
integrals from products of local tests, integral matrix indicators
outside a finite set of places, and sum them in (13.8.1). The Lemma of
Deligne, Kazhdan and Vignéras, *Représentations des algèbres centrales
simples p-adiques* (1984), B.1.e, printed pp. 80–81, divides two global
functional equations written with partial `L`-functions and
`ε`-factors. A comparison written instead with individual global zeta
integrals divides by one of them and needs a test for which it is
nonzero. The derived argument for this uses that on the support of an
integral finite test the absolute value of the reduced norm is at most
one. This module proves the local and global facts about this absolute
value. Here `A` is a central simple algebra
over the number field `F`, `G` is the unit group scheme
`FiniteAlgebraUnits.groupScheme (Module.finBasis F A)` and
`reducedNormAbs F A` is the idelic absolute value of the reduced norm on
the adelic points of `G`.

## Results

- `continuous_reducedNormAbs_of_simple`: `reducedNormAbs F A` is
  continuous. Unlike `DivisionZeta.continuous_reducedNormAbs` in
  `Langlands.Automorphic.DivisionZeta.ScalarSplit`, which assumes that
  `A` is a division algebra, it holds for every central simple `A`; the
  proof writes the value as the norm of the continuous reduced-norm
  character.
- `DivisionZeta.reducedNormAbs_pos` gives strict positivity at every adelic point.
- `reducedNormAbs_ofFinite_eq_finprod`: at a point `b` of the finite
  adelic group, it is the finite-support product over the finite places
  `p` of the local absolute values `finiteReducedNormAbs F A p (b_p)`.
- `reducedNormAbs_ofFinite_le_one_iff_eq_one`: if every local value at
  `b` is at most one, then the global value is at most one, and it equals
  one if and only if every local value equals one.
- `finiteReducedNormAbs_eq_chartDet`: for an isomorphism
  `t : F_p ⊗_F A ≃ M_{r+1}(F_p)`, the local value at `x ∈ G(F_p)` is the
  norm of the determinant of the matrix `matrixChart A p r t x`.
- `finiteReducedNormAbs_le_one_of_chartIntegral`: if this matrix has
  entries in the ring of integers of `F_p`, the local value is at most
  one, and it equals one if and only if `x` lies in the integral open
  subgroup `integralOpenSubgroup A p r t`, the preimage of
  `GL_{r+1}(𝒪_p)`.
- `finiteReducedNormAbs_eq_one_of_regularDet`: if the determinant of left
  multiplication by `x` on `F_p ⊗_F A` has normalized absolute value one,
  the local value is one.

## Proof

Continuity and positivity follow by writing the absolute value as the
idelic norm of the reduced-norm character (`reducedNormAbs_eq_characterNorm`).
The same identity and `coe_characterNorm_eq_prod_localCharacterNorm` give
the product formula. The archimedean factors at a finite adelic point are
one, and the local finite factors have finite multiplicative support. A
finite product of factors in `[0, 1]` equals one exactly when every factor
equals one. The chart formula follows from `reducedNorm_eq_chart_det_fintype`.
An integral matrix has integral determinant, and it lies in
`GL_{r+1}(𝒪_p)` exactly when its determinant is a unit
(`mem_integralSubgroup_of_det` and `valuation_det_eq_one`). For the last
result, the determinant of left multiplication is the `n`-th power of the
reduced norm, where `n` is the reduced degree
(`det_mulLeft_eq_reducedNormOf_pow`). The normalized absolute value of
an element of `F_p` is a power of its norm, and a nonnegative real number
whose positive power is one is itself one.
