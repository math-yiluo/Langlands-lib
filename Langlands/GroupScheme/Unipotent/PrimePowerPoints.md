# Rational points of unipotent groups in positive characteristic

Module `Langlands.GroupScheme.Unipotent.PrimePowerPoints`, namespace `Langlands.GroupScheme`.
All declarations are at an arbitrary universe `u`.

## Setting

`k` is a field of characteristic `p` (`[Fact p.Prime] [CharP k p]`) and `G` a group scheme over
`Spec k`. `IsUnipotent G` is the Library's predicate: every nonzero finite-dimensional
representation has a nonzero fixed vector. `rationalPoints G` is the group of `k`-points.

These are the standard facts that in characteristic `p` the rational points of a unipotent
group are exactly `p`-power torsion (for example Borel, *Linear algebraic groups*, I.4.8 and
§15); they are used for KP Corollary 8.5.12(2) in the form of a `p`-power torsion argument on
special fibres.

## Statements

- `IsUnipotent.exists_pow_prime_pow_eq_one`: if `k` is perfect and `G` is affine and locally of
  finite type with `IsUnipotent G`, every `x ∈ G(k)` satisfies `x ^ (p ^ m) = 1` for some `m`.
- `isUnipotent_of_forall_pow_prime_pow_eq_one`: if `k` is algebraically closed, `G` is smooth
  and affine, and every `x ∈ G(k)` satisfies `x ^ (p ^ n) = 1` for some `n`, then
  `IsUnipotent G`.

## Implemented proof

For the first statement, `exists_mono_matrixRepresentation` gives a monomorphic matrix
representation `ρ` of `G`. By `perfectFieldUnipotentRationalPoints` the matrix `ρ(x) - 1` is
nilpotent, so `(ρ(x) - 1)^{p^m} = 0` for `p^m` at least its nilpotency index; in
characteristic `p` this is `ρ(x)^{p^m} = 1` (`sub_pow_char_pow_of_commute`). Since `ρ` is
monomorphic, `ρ.rationalMatrix` is injective (`rationalMatrix_injective`), so
`x^{p^m} = 1`. A representation of dimension zero is injective into a trivial group, so then
`x = 1`.

The second statement is the argument of the private lemma `unipotent_of_pPower_points` of the
module `TorusFiltration.PositiveUnipotentProof`, stated here publicly: a smooth group over an
algebraically closed field is reduced, so its rational points are schematically dense
(`isIso_of_forall_rationalPoint_factors`), and `ρ(x)^{p^n} = 1` makes `ρ(x) - 1` nilpotent in
characteristic `p`; `perfectFieldUnipotentRationalPoints` concludes.
