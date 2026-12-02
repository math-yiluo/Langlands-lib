# Interval parameters of the residual spectrum of `GL_n`

In §§II.1–II.3 of *Le spectre résiduel de GL(n)*, Mœglin and Waldspurger group the
inducing blocks into intervals. An interval contains repeated copies of one cuspidal
representation, so the blocks in that interval have a common rank. The affine
plane `V(p)` in §II.2 imposes the shift `s_j - s_(j+1) = 1` for successive blocks
in each interval. Its point `λ(p)` has a centred segment of real exponents on each
interval. The parameter space `Z(p)` in §II.3 subtracts `λ(p)` from the slice
`Re(s) = λ(p)` and records the common imaginary shift on each interval.

The module `Langlands.Global.GeneralLinearResidualIntervalParameters` uses `Fin k`
for the interval labels and `Fin (m i)` for the positions in interval `i`. Here
`m i` is its length and `d i` is the rank of each block in it.

- `intervalExponent m j` is the real number `(m + 1) / 2 - (j + 1)`. It ranges
  from `(m - 1) / 2` to `(1 - m) / 2`, as in `λ(p)`. The proof that its sum is
  zero pairs positions using `Fin.revPerm`.
- `IntervalParameterSlice m d` is the subset of the complex determinant parameters
  on `V(p)` with real parts prescribed by `λ(p)`. The central equation of `X(M)`
  in §II.1 becomes `∑ i, ∑ j, d i * s i j = 0` in the interval coordinates.
- `IntervalCentreSpace m d` is the kernel of the real linear form
  `z ↦ ∑ i, (m i * d i) * z i`. Each `z i` is the imaginary part of the common
  translation on interval `i`, so the equation comes from the imaginary part of
  the central equation of `X(M)`.

The equivalence `intervalParameterSliceEquiv` adds `I * z i` to each centred
exponent in interval `i`. The zero sums of the centred exponents and the condition on
`z` give the real and imaginary parts of the central equation. In the other direction,
the consecutive difference condition implies equality of the imaginary parts along
each interval. The inverse takes the imaginary part of the first position of each
interval.

`finrank_intervalCentreSpace` computes the dimension as `k - 1` when there is at
least one interval and all lengths and block ranks are positive. A vector supported on
the first interval shows that the linear form is surjective, and rank-nullity computes
the dimension of its kernel. Thus `subsingleton_intervalParameterSlice_iff` gives
one interval exactly when the parameter slice is a single point. In that case
`eq_intervalExponent_of_subsingleton` identifies the point with the centred
parameters obtained from the zero translation. These are the parameter computations
used at the end of §II.3 to extract the one-point contributions from the interval
decomposition.

## Source

C. Mœglin and J.-L. Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci. École Norm.
Sup. 22 (1989), 605–674. `moeglin-waldspurger-1989-residual-spectrum`, SHA-256
`a46e3549d05d2cd39f396ef326840f4484f3935ff3daa17e6339091962de9e94`. The equation of
`X(M)` near the end of §II.1 is on p. 644 (PDF p. 41). The interval partition,
`V(p)`, and `λ(p)` are defined in §II.2, pp. 645–646 (PDF pp. 42–43). The coordinates
`z(s)` and the one-point contributions of `Z(p)` are described in §II.3, pp. 647–649
(PDF pp. 44–46).
