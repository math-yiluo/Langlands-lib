# Finiteness of crossed homomorphisms and differences of classes with equal invariant

Module `Langlands.Endoscopy.Rigid.GerbeInputs`, namespace `Langlands.Endoscopy.Rigid`.

Auxiliary facts used for the uniqueness of the canonical extension of `Γ` by `u`
(T. Kaletha, *Rigid inner forms of real and p-adic groups*, Ann. of Math. 184 (2016), §3.2;
see `Langlands.Endoscopy.Rigid.GerbeUniqueness`). They are standard: the finiteness of `Z¹`
given finiteness of `A` and `H¹`, the additivity of the map from cocycles to their classes,
and characteristic zero for the local fields of `IsLocalInvariant`.

## Declarations

- `finite_crossedHom_of_finite_cohomology (A : Rep k G) [IsSmoothRep A] [Finite A]
  [Finite (cohomology A 1)]`: for a topological group `G`, the locally constant crossed
  homomorphisms `f : G → A` (`f (g h) = f g + g · f h`) form a finite set.
- `HasInvariant.mul_inv`: for `inv : H²(Γ, Kˣ) → ℚ/ℤ` with `inv (x - y) = inv x - inv y`, if
  `f` and `f'` represent classes of invariants `q` and `q'` (`HasInvariant`), then the pointwise
  quotient `f / f'` represents a class of invariant `q - q'`.
- `GerbeCocycles` supplies `IsLocalInvariant.charZero_sepClosure` for the separable closure
  of a field carrying a local invariant.

## Proofs

`finite_crossedHom_of_finite_cohomology`: each crossed homomorphism `f` is the evaluation of a
`1`-cocycle `z_f` (`exists_cocycles_one_of_crossedHom`). Choose for every class in `H¹(G, A)`
a crossed homomorphism `f₀` whose cocycle has that class (`Function.invFun`). For each `f`,
the cocycle `z_f - z_{f₀}` with `f₀` the representative of the class of `z_f` has class `0`,
so by `cohomologyπ_one_eq_zero_iff` there is `a_f : A` with `f g - f₀ g = g · a_f - a_f`.
The map `f ↦ (class of z_f, a_f)` into the finite set `H¹(G, A) × A` is injective, since `f`
is recovered as `f₀ + (g ↦ g · a_f - a_f)`.

`HasInvariant.mul_inv`: if `c` and `c'` are cocycles realizing `f` and `f'`, the cocycle
`c - c'` realizes `f / f'` (the cycle inclusion and `cocycleFunction` are additive, and
`Additive.ofMul (x y⁻¹) = ofMul x - ofMul y`), and its class is the difference of the classes,
with invariant `q - q'` by the hypothesis on `inv`.
