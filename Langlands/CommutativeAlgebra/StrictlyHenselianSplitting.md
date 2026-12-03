# Splitting of polynomials with separable reduction over strictly henselian rings

The module `Langlands.CommutativeAlgebra.StrictlyHenselianSplitting` proves a standard
consequence of Hensel's lemma. Let `A` be a strictly henselian local ring, that is, a henselian
local ring with separably closed residue field (Mathlib's `IsStrictlyHenselianLocalRing`). Then
a monic polynomial over `A` whose reduction modulo the maximal ideal is separable splits into
linear factors over `A`.

## Results

- **`exists_multiset_eq_prod_X_sub_C_of_separable_map_residue`**: if `f ∈ A[X]` is monic and
  its reduction `f̄` is separable, then `f = ∏ (X - r)` over a multiset of roots `r ∈ A`. The
  proof is by induction on the degree. If the degree is positive, `f̄` has a root in the
  separably closed residue field (`IsSepClosed.exists_root`). Since `f̄` is separable, its
  derivative does not vanish at that root, so `f'` is a unit at any lift `r₀`. Hensel's lemma
  (`HenselianLocalRing.is_henselian`) gives a root `r` of `f` with `r ≡ r₀`. The quotient
  `f /ₘ (X - r)` is monic of smaller degree, and its reduction divides `f̄`, so it is again
  separable (`Polynomial.Separable.of_mul_right`).
- **`mem_range_of_isRoot_map_of_separable_map_residue`**: let `φ : A → B` be a ring map to a
  domain and `f` as above. Every root `b ∈ B` of `φ(f)` lies in the image of `φ`: the image of
  `f` is `∏ (X - φ(r))`, and in a domain one of the factors vanishes at `b`.
- `separable_X_pow_sub_X_of_natCast_eq_zero`: over a commutative ring in which the integer `q`
  vanishes, `X ^ q - X` is separable, since its derivative `q X ^ (q - 1) - 1 = -1` is a unit.
- **`mem_range_of_pow_eq_self`**: let `φ : A → B` be a ring map from a strictly henselian local
  ring to a domain and `q > 1` an integer with `q = 0` in `A`. Every `b ∈ B` with `b ^ q = b`
  lies in the image of `φ`. This applies the previous results to `f = X ^ q - X`; its reduction
  is separable because `q = 0` in the residue field.

In the strict end ring of a finite field `κ` (module `StrictTargetTraitRange`), the last result
is applied with `q` a power of the cardinality of `κ`: the constants are the solutions of
`b ^ q = b` for such `q`.
