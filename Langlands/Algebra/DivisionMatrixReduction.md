# Integral matrices over a local division algebra with invertible reduction

Let `K` be a nonarchimedean local field, `D` a finite-dimensional central division algebra over
`K`, `v = localReducedNormValuation K D` its reduced-norm valuation (multiplicative, with values
in an ordered group with zero), `𝒪 = {x | v x ≤ 1}` its valuation ring and `k_D` the residue
division ring. This module proves that a square matrix with entries in `𝒪` whose reduction
modulo the maximal ideal is invertible over `k_D` is invertible over `𝒪`. This is the
noncommutative form of the familiar fact that `GL_m(𝒪)` is the preimage of `GL_m(k_D)` under
reduction, for matrices with entries in `𝒪`.

## Statements

All declarations are in the namespace `Langlands.CentralDivision`; `m` is a finite type with
decidable equality.

- `integers K D : Subring D`: the valuation ring `(localReducedNormValuation K D).integer`.
- `residue K D`: the residue division ring `DivisionValuation.Residue (localReducedNormValuation
  K D)`, and `residueMap K D : integers K D →+* residue K D` the reduction map
  `DivisionValuation.reduction`.
- `residueMap_eq_zero_iff`: `residueMap K D x = 0 ↔ v x < 1`; `residueMap_surjective`.
- `eq_zero_of_vecMul_eq_zero_of_isUnit`: over any ring, if `x` is a unit of `Matrix m m R` and
  `w ᵥ* x = 0` for a row vector `w`, then `w = 0`.
- `exists_valuation_le_vecMul`: let `x : Matrix m m (integers K D)` have invertible reduction
  `x.map (residueMap K D)`. For every `w : m → D` and `i : m` there is `j` with
  `v (w i) ≤ v ((w ᵥ* X) j)`, where `X = x.map Subtype.val` is `x` as a matrix over `D`.
- `isUnit_of_isUnit_map_residueMap`: if `x : Matrix m m (integers K D)` has invertible
  reduction `x.map (residueMap K D)`, then `x` is a unit of `Matrix m m (integers K D)`.

## Proof

`exists_valuation_le_vecMul`: choose `i₀` with `v (w i₀)` maximal. If `w i₀ = 0`, then `v (w i) = 0`
and `j = i` works. Otherwise suppose, for a contradiction, that
`v ((w ᵥ* X) j) < v (w i)` for all `j`. The row `w' = (w i₀)⁻¹ w` has entries in `𝒪` and
`w' i₀ = 1`. Each entry of `w' ᵥ* X = (w i₀)⁻¹ (w ᵥ* X)` has valuation `< v (w i) / v (w i₀) ≤ 1`,
so the reduction of `w'` is killed by the invertible reduction of `x`. By
`eq_zero_of_vecMul_eq_zero_of_isUnit` the reduction of `w'` is zero, contradicting
`w' i₀ = 1`.

`isUnit_of_isUnit_map_residueMap`: the ring `Matrix m m D` is Artinian, so a matrix is a unit
as soon as it is right-regular (`IsArtinianRing.isUnit_iff_isRightRegular`), which for matrices
means that `w ↦ w ᵥ* X` is injective (`isRightRegular_iff_vecMul_injective`). If
`(w - w') ᵥ* X = 0`, then `exists_valuation_le_vecMul` gives `v ((w - w') i) ≤ 0` for every `i`,
so `w = w'`. Hence `X` has an inverse `Y` in `Matrix m m D`. Row `i` of `Y` is mapped by `X` to
row `i` of the identity matrix, whose entries have valuation at most `1`; by
`exists_valuation_le_vecMul` again every entry of `Y` has valuation at most `1`. So `Y` comes
from a matrix `y` over `𝒪`, and `x y = y x = 1` holds over `𝒪` because it holds after the
injective map `Matrix.map Subtype.val`.
