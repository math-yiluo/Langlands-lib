# Iwasawa decomposition for the group of an unramified chart

Module `Langlands.Shimura.Satake.ChartIwasawa`, namespace
`Langlands.Shimura.KottwitzUnramified.Satake`.

## Setting

`c : UnramifiedChart σ p n` is an unramified chart at a finite place `p` of `ℚ`. A point `g` of
`G(ℚ_p) = LocalPoints σ p` has matrix coordinates `x = pointUnit c.charts g` in
`Π_{w ∣ p} GL_n(K_w)` (written `coords g` in the file). It satisfies the similitude equation
`x θ(x) = μ(g)`, where `θ(x)_w k l = c_w(x_{w̄}(rev l)(rev k))` is the transported involution.
The Borel subgroup `c.borel` consists of the points whose coordinates are upper triangular at
every place. The level `c.level` consists of the points whose coordinates and their inverses
are integral.

## Main result

`exists_mul_mem_borel`: every point `g` has some `k ∈ c.level` with `g k ∈ c.borel`, that is,
`G(ℚ_p) = B K_p` (Iwasawa decomposition, Cartier, *Representations of p-adic groups: a survey*,
Corvallis I (1979), §3.5, printed p. 140, source `cartier-1979-representations-padic-groups`).

## Tools

The section `Tools` repeats, without the `private` modifier, auxiliary facts from the proof of
`unramifiedChartHeckeCommutative` (module `Langlands.Shimura.Unitary.UnramifiedChartHeckeProof`),
so that later modules can use them:

- `chart_involution_mul`, `chart_involution_involutive`, `chart_involution_one`: `θ` is an
  anti-automorphism of order two. `involution_mem_integral`: `θ` preserves integral matrices.
- `exists_level_of_integral_isometry`: an integral matrix product `X` with `X θ(X) = 1` is the
  coordinate of a point of the level with multiplier `1`. The point is built with the
  Library's `mkPoint`.
- `matrixAt q X` inserts a matrix at the place `q` and the identity elsewhere (`matrixAt_self`,
  `matrixAt_other`, `matrixAt_integral`). `involution_at_eq_one`: if `X` is the identity at `q̄`,
  then `θ(X)` is the identity at `q`.
- `transferHom` reads the chart map `c_q : K_{q̄} → K_q` at a place with `q̄ = q` as an
  endomorphism of `K_q` (`transferHom_apply`, `transferHom_integral`). `conjPlace_ne_of_ne`
  and `rev_fixed_unique` (at most one index is fixed by `rev`) are small combinatorial facts.
- `lift_split_level`: at a split place `q` (`q̄ ≠ q`), an integral matrix with integral inverse
  at `q` is the coordinate at `q` of a point of the level that is the identity away from
  `q, q̄`.

## Proof

- `exists_upper_fixed_place`: at a place with `q̄ = q`, the coordinate `X = x_q` is a
  similitude for the antidiagonal adjoint with the involution `c_q`. `antidiagonalIwasawa`
  gives an integral isometry `V` with `X V` upper triangular. The matrix product `matrixAt q V`
  is the coordinate of a point `b` of the level by `exists_level_of_integral_isometry`, and
  `g b` is upper triangular at `q`. The preparation (the involution `c_q` and the similitude
  equation at `q`) is the same as in the Library's proof of the Cartan decomposition at such
  places.
- `exists_upper_split_place`: at a split place, the Iwasawa decomposition of `GL_n`
  (`GeneralLinear.Iwasawa.exists_upperTriangular_mul`) writes `x_q = B k` with `B` upper
  triangular and `k ∈ GL_n(O_q)`. `lift_split_level` lifts `k⁻¹` to a point `b` of the level
  that is the identity away from `q, q̄`. Then `g b` is upper triangular at `q`.
- `upper_at_conj`: if `x_q` is upper triangular, so is `θ(x)_{q̄}`. The similitude equation
  `x_{q̄} θ(x)_{q̄} = μ` then makes `x_{q̄}` a multiple of the inverse of `θ(x)_{q̄}`, which is
  upper triangular by Mathlib's `Matrix.blockTriangular_inv_of_blockTriangular`.
- `exists_mul_mem_borel`: induction on a finite set `s` of places, with the statement that
  some `k ∈ c.level` makes `g k` upper triangular at every place of `s`. To add a place `q`,
  right multiplication by the point `b` from one of the two previous lemmas makes `g k b`
  upper triangular at `q`. It does not change the coordinates away from `q, q̄`. At `q̄` the
  coordinate is upper triangular by `upper_at_conj`.
