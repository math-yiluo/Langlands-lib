# Descent of cocycles along solvable and cyclotomic extensions

Module: `Langlands.GroupScheme.Rational.SolvableCocycleDescent`.

The module proves that triviality of a cocycle of an affine group scheme over a field
descends along a finite Galois extension with solvable Galois group, provided cocycles on
Galois covers of the relevant prime degrees vanish over all finite intermediate fields of the
separable closure. It specializes this to cyclotomic extensions. It is the iteration of the
inflation–restriction sequence along a tower of cyclic extensions of prime degree, as used
by Platonov and Rapinchuk on printed p. 378 (Section 6.8) to deduce `H¹(K, G_0) = 1` from
Theorem 6.29 for groups of type `E_6`, `E_7` and `E_8`.

## Setting

Throughout, `K : Type u` is a field and `G` an affine group scheme over `Spec K`
(`[IsAffineHom G.X.hom]`). Intermediate fields are intermediate fields of
`SeparableClosure K / K`. `P : ℕ → Prop` is a property of primes. The hypothesis common to
the main theorems is

```lean
hcyc : ∀ (F : IntermediateField K (SeparableClosure K)) [FiniteDimensional K F]
  (F₁ : Type u) [Field F₁] [Algebra F F₁] [FiniteDimensional F F₁] [IsGalois F F₁],
  (Module.finrank F F₁).Prime → P (Module.finrank F F₁) →
  ∀ ζ : Cocycle ((GroupScheme.baseChange (Spec.algebraMap K F)).obj G)
    (GaloisCocycle.cover F F₁), ζ.IsTrivial
```

that is, for every finite intermediate field `F`, every cocycle of the base change `G_F` on a
finite Galois field cover `Spec F₁ → Spec F` whose degree is a prime `q` with `P q` is
trivial: `H¹(F₁/F, G(F₁)) = 1`.

## Main results

### `GaloisCocycle.isTrivial_of_solvable_of_baseChangePullback_isTrivial`

Assume `hcyc`. Let `E` be an intermediate field, finite and Galois over `K`, with solvable
Galois group `E ≃ₐ[K] E`, such that every prime factor `q` of `[E : K]` satisfies `P q`. Let
`M₀/K` be a finite Galois extension and `ξ` a cocycle of `G` on `Spec M₀ → Spec K`. If the
base change `ξ.baseChangePullback (Spec.algebraMap K E)` is trivial, then `ξ` is trivial.

In Galois-cohomological terms: a class of `H¹(M₀/K, G)` that dies in `H¹(E M₀ / E, G)` is
trivial, when `E/K` is solvable and the prime-degree cyclic layers satisfy `H¹ = 1`.

### `GaloisCocycle.isTrivial_of_cyclotomic_of_baseChangePullback_isTrivial`

Assume `hcyc`. Let `N` be invertible in `K` (`[NeZero (N : K)]`) and `ζ` a primitive `N`-th
root of unity in the separable closure, and assume that every prime factor `q` of `φ(N)`
(Euler's totient, `N.totient`) satisfies `P q`. Then a cocycle `ξ` of `G` on a finite Galois
field cover `Spec M₀ → Spec K` whose base change to `K⟮ζ⟯` is trivial is trivial.

### `GaloisCocycle.prime_dvd_totient`

A prime factor `q` of `φ(N)` divides `N` or divides `p - 1` for a prime factor `p` of `N`.
This follows from `φ(N) · ∏_{p ∣ N} p = N · ∏_{p ∣ N} (p − 1)`
(`Nat.totient_mul_prod_primeFactors`).

## Proofs

For a finite Galois intermediate field `M`, a cocycle `ν` on `Spec M → Spec K` and an
intermediate field `F`, the private predicate `FixedCoboundary M ν F` says that there is one
point `f ∈ G(M)` with `value ν σ = f · σ(f)⁻¹` for every `σ ∈ Gal(M/K)` fixing `F` pointwise.
The private lemmas `fixedCoboundary_of_relative` and `relative_of_fixedCoboundary` translate
between this predicate and the same identity for the `F`-algebra automorphisms of `M`
restricted to `K`, when `F ≤ M` and `M` is an `F`-algebra by the inclusion.

*Descent step* (private `fixedCoboundary_step`). Let `M` be finite Galois over `K`,
`M₀ → M` a `K`-embedding of a normal extension `M₀/K`, `ξ` a cocycle on `Spec M₀ → Spec K`
and `ξ_M` its refinement to `Spec M → Spec K`. Let `F ≤ F₁ ≤ M` be intermediate fields
with `F₁/F` Galois of prime degree `q`, `P q`. If `ξ_M` is a coboundary on the
automorphisms fixing `F₁`, then by `hcyc` every cocycle of `G_F` on `Spec F₁ → Spec F` is
trivial, and `GaloisCocycle.exists_value_refine_of_restrict` (module
`GaloisCocycleInflationRestriction`, the inflation–restriction exactness for nonabelian
`H¹`) gives that `ξ_M` is a coboundary on the automorphisms fixing `F`.

*Solvable descent.* Choose a `K`-embedding of `M₀` into the separable closure
(`IsSepClosed.lift`) and let `M` be the compositum of its image with `E`; it is finite
Galois over `K`, contains `E`, and `M₀` is a `K`-subalgebra of it. Since the base change of
`ξ` to `E` is trivial, `GaloisCocycle.exists_value_refine_of_baseChangePullback_isTrivial`
makes `ξ_M` a coboundary on `Gal(M/E)`. The theorem
`Langlands.FieldTheory.solvableGaloisPrimeTower` (module `FieldTheory/SolvableGaloisTowerProof`)
gives a chain `⊥ = T 0 ≤ T 1 ≤ … ≤ T n = ⊤` of intermediate fields of `E/K` in which each
step `T (i+1) / T i` is Galois of prime degree. Mapping the chain into the separable closure
(`IntermediateField.lift`), each step keeps its degree (`Algebra.finrank_eq_of_equiv_equiv`)
and stays Galois (`IsGalois.of_equiv_equiv`); its degree divides `[E : K]`
(`Module.finrank_mul_finrank`), so it satisfies `P`. Reverse induction on the chain with the
descent step makes `ξ_M` a coboundary on the automorphisms fixing `lift (T 0) = ⊥`, that is,
on all of `Gal(M/K)`; then `GaloisCocycle.isTrivial_of_forall_value_refine` shows that `ξ`
is trivial.

*Cyclotomic descent.* `K⟮ζ⟯/K` is cyclotomic, hence finite Galois
(`IsPrimitiveRoot.intermediateField_adjoin_isCyclotomicExtension`,
`IsCyclotomicExtension.isGalois`). The map `IsPrimitiveRoot.autToPow` embeds its Galois group
into `(ZMod N)ˣ`, so the Galois group is abelian, hence solvable, and its order `[K⟮ζ⟯ : K]`
(`IsGalois.card_aut_eq_finrank`) divides `|(ZMod N)ˣ| = φ(N)` (`ZMod.card_units_eq_totient`,
`Subgroup.card_dvd_of_injective`). The solvable descent applies.

The descent step and the two descent theorems use the options `maxHeartbeats 1600000` and
`synthInstance.maxHeartbeats 400000`, because instance search over intermediate fields of
the separable closure with inclusion algebras is slow.

## Sources

V. Platonov and A. Rapinchuk, *Algebraic Groups and Number Theory* (1994), registered as
`platonov-rapinchuk-1994-algebraic-groups-number-theory`; printed page `p` is PDF page
`p + 10`. Section 6.8, printed pp. 377–378: a class of `H¹(K, G_0)` that dies over a finite
abelian extension `L/K` whose degree has only prime factors in a set `Π` is trivial when
`H¹(L_{i+1}/L_i, G_0) = 1` for every floor of a tower of cyclic extensions of degree
`p ∈ Π` from `K` to `L`; each passage uses the inflation–restriction sequence (Serre,
*Galois Cohomology*, I.§5.8(a), registered as `serre-1997-galois-cohomology`). The module
proves this for solvable `L/K`, with the Library's natural cocycles on finite Galois covers.
