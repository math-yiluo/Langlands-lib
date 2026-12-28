# Scalar changes of a principal quadratic lift

For a number field \(K\), a radicand \(d\in K\) and a finite set \(T\)
of finite places, consider a unit \(x\) in the quadratic algebra.
Even fixing its Hilbert image \(x/\bar x\) and all its norm moduli at
the places in \(T\) leaves infinitely many possible values of the product
outside \(T\). This is an arithmetic limitation on `exists_truncation`
in `RealProductTruncation`, which chooses a set for a prescribed finite
family. The argument works for split quadratic algebras as well.

## The scalar and its powers

`finiteProduct_norm` computes the product of the finite factors as the
reciprocal of the absolute value of
\(N_{K/\mathbf Q}(N(x))\), with both sides viewed in \(\mathbf C\).
Here \(N\) is the norm of the quadratic algebra to \(K\). The proof
uses `finiteModulus_apply`, the equivalence of finite places with
prime ideals of height one, and Mathlib's
`NumberField.FinitePlace.prod_eq_inv_abs_norm`. Finite multiplicative
support justifies passing through the two coercions and proves the
product and power rules.

`scalarInteger` is
\[
 b=1+\prod_{v\in T}N\mathfrak p_v .
\]
Each prime ideal contains its absolute norm, so \(b\) is congruent to
one at each selected prime. The empty product gives \(b=2\). In every
case \(b>1\), and `scalarStep` is the corresponding unit of \(K\).
Its scalar image in the quadratic algebra has norm \(b^2\), hence
local modulus one at every selected place and full finite product
\(b^{-2[K:\mathbf Q]}\). The latter has distinct natural powers.

`scalarLift T x n` multiplies \(x\) by the \(n\)-th power of this scalar.
`hilbertMap_scalarUnits` proves invariance of the Hilbert image, and
`scalarLift_finiteModulus` gives invariance at each selected place.
`scalarLift_omitted_injective` follows by multiplying an equality of
omitted products by the common truncated product and cancelling the full
product of \(x\). In particular the omitted products for \(n=0,1\)
cannot both be one. Thus `exists_lift_outside` supplies a lift over the
same point with the same selected moduli on which truncation fails.
This conclusion allows the lift to vary over the fibre.
