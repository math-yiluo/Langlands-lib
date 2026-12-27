# Uniform residual matrix conversion and the rank-zero sections

`Classical.cocycle G` converts each bounded parameter representative of `G` into a `ResidualCocycle` in the pinned coordinates of `GenericIntertwining.ClassicalAdjoint`. The definition assembles the conversions of `ResidualCocycle` and `EvenCocycle` by cases on the family in `TemperedParameter.Family`.

| Group | `kind` | `rank` | `twist` |
|---|---|---|---|
| $Sp_{2n}$ | `symplectic` | $n$ | `split` |
| $SO_{2n+1}$ | `odd` | $n$ | `split` |
| $SO_{2n}$ | `even` | $n$ | `orthogonal` for positive rank and nonsplit form, `split` otherwise |
| $U_N$ | `linear` | $N$ | `unitary` |

The rank here counts diagonal coordinates of the absolute datum. The matrix degree is `ClassicalAdjoint.size G.kind G.rank`. The conversion takes a representative because entries of matrices depend on a choice in the conjugacy class.

## Trivial residual factors

For $Sp_0$, $SO_1$ and $SO_0$ the parameter type is `PUnit`. The split L-group in these cases is the direct product of the matrix dual group and $W_{\mathbb R}$. `zeroDual_eq_one` proves triviality of the rank-zero matrix dual. The matrices have degree zero except in the symplectic family, where the one-by-one orthogonal matrix has determinant one and hence equals the identity.

`zeroSectionEquiv` identifies the one-element type with all homomorphic sections of this projection. It sends its element to `zeroSection`, the map $w\mapsto(1,w)$. Uniqueness follows by comparing the trivial first coordinate and the prescribed projection. Thus the same assignment applies to any representation of a trivial residual factor. The first coordinate agrees with `trivialCocycle` and is the Weil representation `zeroStandard`. Its identity matrices are diagonal, so the semisimplicity condition holds. The remaining admissibility conditions hold for the constant homomorphism, and the image is a singleton. `zeroStandard_tempered` records boundedness. For $U_0$, `Classical.cocycle` uses the full unitary construction, just as in positive dimensions.
