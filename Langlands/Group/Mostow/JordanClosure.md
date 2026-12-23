# Semisimple parts of one-parameter subgroups of polynomially defined matrix groups

The module `Langlands.Group.Mostow.JordanClosure` proves that the Lie algebra of a closed
subgroup of `GL_ι(ℂ)` defined by polynomial equations contains the semisimple Jordan part of
each of its elements. This is the classical fact that the Lie algebra of a linear algebraic
group is closed under Jordan decomposition. Throughout, `ι` is a finite type with decidable
equality.

A subgroup `H` is *polynomially defined*, `IsPolynomiallyDefined H` from
`Langlands.Group.AlgebraicMatrixPowers`, when it is the common zero set of a family of
polynomials in the entries and the inverse entries.

## Main results

- `Langlands.Group.Mostow.expUnit_smul_mem_of_forall_real`. Let `H` be polynomially defined
  and let `S, N` be matrices with `S U = U · diagonal d` for an invertible `U`, `N ^ k = 0` and
  `S N = N S`. If `exp (t (S + N)) ∈ H` for every real `t`, then `exp (a S) ∈ H` for every
  complex `a`.
- `Langlands.Group.Mostow.jordanSemisimplePart_mem_lieSubmodule`. If `H` is polynomially
  defined and closed, and `X` lies in its Lie algebra `lieSubmodule H hH` (the matrices `X`
  with `exp (t X) ∈ H` for all real `t`), then so does the matrix of
  `Langlands.LinearAlgebra.jordanSemisimplePart (toLin' X)`.

## Proof

The entries of `exp (t S) exp (u N)` are *exponential polynomials* `∑ μ e^{t μ} q_μ(u)` in two
complex variables. The exponents `μ` are the diagonal entries `d`. The polynomials `q_μ`
come from the finite expansion `exp (u N) = ∑_{j < k} uʲ Nʲ / j!`
(`exp_smul_eq_sum_of_pow_eq_zero`). The module encodes these expressions formally as `ExpPoly`,
the monoid algebra of the additive group `ℂ` (the exponents) over the polynomials in `u`, with
the evaluation `ev t u`. The lemma `exp_mul_exp_eq_map_ev` writes the entries of
`exp (t S) exp (u N)` as values of the formal matrix `formalMatrix`. The lemma
`values_expUnit_mul_expUnit` does the same for the coordinates (entries and inverse entries).

Each defining polynomial `p` of `H`, composed with these coordinates, gives one formal
exponential polynomial `Q`. Since `S` and `N` commute, `exp (t S) exp (t N) = exp (t (S + N))`,
so `ev t t Q = 0` for all real `t`. The uniqueness lemma `eq_zero_of_ev_diag` (an exponential
polynomial vanishing on the real diagonal is zero) uses
`Langlands.Analysis.ExponentialPolynomialSeriesUniqueness`, and gives `Q = 0`. Evaluating at
`(a, 0)` shows that `exp (a S)` satisfies every defining equation.

For the Jordan closure, write `X = S + N` with `S` the semisimple and `N` the nilpotent Jordan
part. `S` is diagonalizable over `ℂ` (`exists_unit_mul_eq_diagonal_of_isSemisimple`), `N` is
nilpotent and the two commute. Apply the first result to `t X` for real `t`.
