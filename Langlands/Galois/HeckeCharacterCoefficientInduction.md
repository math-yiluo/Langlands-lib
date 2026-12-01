# Euler polynomials of induced and twisted coefficient realizations

Module `Langlands.Galois.HeckeCharacterCoefficientInduction`, namespace
`Langlands.GaloisRepresentation`. It computes Euler polynomials of continuous Galois
representations built from realizations of Hecke characters
(`IsCoefficientRealization`, module `Langlands.Galois.HeckeCharacterCoefficientRealization`):
inductions, twists, and restrictions to finite extensions. It also collects the corresponding
identities among induced Euler polynomials of Hecke characters.

## Scaling the variable

- `comp_C_mul_X_comp_C_mul_X`: `(P(aX))(bX) = P(abX)`.
- `comp_C_mul_X_injective`: over a field, `P(cX) = Q(cX)` with `c ≠ 0` implies `P = Q`.

## Euler polynomials of multisets

`multisetEulerPolynomial m = ∏_{z ∈ m} (1 - z X)`.

- It turns sums into products (`multisetEulerPolynomial_add`) and `a • m` into the `a`-th power
  (`multisetEulerPolynomial_nsmul`).
- It commutes with ring homomorphisms (`multisetEulerPolynomial_map`).
- Scaling the variable by `c` multiplies the reciprocal roots by `c`
  (`multisetEulerPolynomial_comp`).
- `eulerPolynomial_eq_multisetEulerPolynomial`: the Euler polynomial of a spectrum
  `s : Eigenvalues n` is that of its multiset of values.
- `reverse_X_sub_C_of_field` and `multisetEulerPolynomial_eq_reverse`: over a field it is the
  reverse of `∏_{z ∈ m} (X - z)`.

## Restriction along an arbitrary embedding of algebraic closures

- `chosenClosureRingHom f` is the ring homomorphism underlying Mathlib's chosen closure
  embedding for `f : K →+* E`. It satisfies `chosenClosureRingHom_commutes` and
  `chosenClosureRingHom_map`, which commutes it with `Field.absoluteGaloisGroup.map f`.
- `algebraMapClosureEmbedding` is this map for `algebraMap K E`, as a `K`-algebra map for the
  given algebra structure. `absoluteGaloisGroup_map_algebraMap_eq` identifies
  `Field.absoluteGaloisGroup.map (algebraMap K E)` with restriction along it.
- `pullbackAlgebraMapEquiv ι A`: Mathlib's pullback along `algebraMap K E` is equivalent to the
  pullback along any `K`-embedding `ι` of algebraic closures. The two restrictions differ by
  conjugation (`pullbackAlongClosureEquiv`).
- `HasEulerPolynomialAt.pullbackAlongClosure_multisetEulerPolynomial`: let `C` be algebraically
  closed and `A` a representation of `Gal(K̄/K)` with Euler polynomial
  `multisetEulerPolynomial m` at `v`, where `m` has `rank A` elements. Then at every place `w | v`
  of `E`, the restriction along `ι` has Euler polynomial
  `multisetEulerPolynomial (m.map (· ^ f(w|v)))`. This follows from
  `QuadraticFrobeniusPatching.hasEulerPolynomialAt_pullback_pow`, since the roots of
  `∏ (X - z)` are `m` (`roots_multiset_prod_X_sub_C`). `pullbackAlgebraMapEquiv` with
  `QuadraticFrobeniusPatching.hasEulerPolynomialAt_equiv` transfers it to the restriction
  along `ι`.

## Twists

`HasEulerPolynomialAt.twist_of_frobenius`: let `χ` be a continuous character, trivial on local
inertia at `v`, with value `c` at every geometric Frobenius lift at `v`. If `A` has Euler
polynomial `P` at `v`, then `twist χ hχ A` has Euler polynomial `P(cX)` at `v`
(`isUnramifiedAt_twist`, `eulerPolynomial_twist`).

## Inductions

`IsCoefficientRealization.eventually_hasEulerPolynomialAt_inducedObject`: let `ρ` realize `χ`
through `j`, and let `e : K̄ → Ē` be an embedding of algebraic closures. At almost every finite
place `v` of `K`:

- `E/K` and `χ` are unramified above `v`;
- for every family of uniformizers `ϖ` above `v`, `HeckeInduction.inducedObject e ρ` has Euler
  polynomial `j(∏_{w | v} (1 - χ_w(ϖ_w) X ^ f(w|v)))`.

The exceptional set collects the places below the places of `E` where the realization fails,
and the places ramified in `E` or in its normal closure (`finite_setOf_ramified`). At the other
places, `HeckeInduction.hasEulerPolynomialAt_inducedObject` applies with `c w = j (χ_w(ϖ_w))`.
The argument is that of `heckeCharacterGaloisInduction`.

## Induced Euler polynomials of products

For a finite extension `E'/E`, a place `v` of `E` and a family of uniformizers `ϖ` above `v`:

- `inducedEulerPolynomial_mul_normPower`: the induced Euler polynomial of `ξ · ‖·‖^{b/2}` is that
  of `ξ` with the variable scaled by `q_v ^ (-b/2)` (`Cohomology.Weights.radius q_v (-b)`). By
  `normPower_uniformizer`, the value of `‖·‖^{b/2}` at a uniformizer above `v` is
  `(q_v ^ (-b/2)) ^ f(w|v)`.
- `inducedEulerPolynomial_mul_normComp`: if `E'/E` is unramified above `v` and `χ` is
  unramified at `v`, the induced Euler polynomial of `ξ · (χ ∘ N_{E'/E})` is that of `ξ` with the
  variable scaled by `χ_v(ϖ_v)`, for any uniformizer `ϖ_v` of `E_v`. By
  `HeckeCharacter.normComp_finiteComponent_uniformizer`, `(χ ∘ N)_w(ϖ_w) = χ_v(ϖ_v) ^ f(w|v)`.
