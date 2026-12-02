# Proof: rationality of divisible torsion under unipotent monodromy

The module proves
`Langlands.AbelianScheme.unipotentMonodromyDivisibleTorsion :
UnipotentMonodromyDivisibleTorsionStatement.{u}`
(statement page: `Langlands/AbelianScheme/UnipotentMonodromyDivisibleTorsionStatement.md`).
Let `A` be an abelian variety over a field `L` and `ℓ` a prime invertible in `L` such that
every element of the finite étale fundamental group of `Spec L` acts unipotently on the
rational `ℓ`-adic Tate module of `A`. Let `L'` be a finite separable extension of `L` and
`a 0, a 1, …` points of `A` over `L'` with `a 0 ^ (ℓ ^ ν) = 1` and `a (r + 1) ^ ℓ = a r`.
Then each `a r` is the restriction of a point of `A` over `L`.

## Auxiliary lemmas

The namespace `Langlands.AbelianScheme.UnipotentMonodromyDivisibleTorsion` contains three
lemmas.

- `apply_eq_of_pow_apply_eq`: let `U` be an endomorphism of a vector space over a field of
  characteristic zero with `U - 1` nilpotent. If `U ^ N v = v` for some `N > 0`, then
  `U v = v`. Proof: `(∑_{i<N} U ^ i) (U - 1) = U ^ N - 1` kills `v`, and the geometric sum
  is a unit by the Library lemma `isUnit_geom_sum_of_isNilpotent_sub_one`, because `N` is
  invertible.
- `exists_pow_smul_eq`: if a group acts on a finite type, every element `g` has a power
  `g ^ N` with `N > 0` fixing a given point. Take `N` to be the order of the permutation
  given by `g`.
- `kernelLevelEquiv_symm_comp`: for an element `y` of the `n`-torsion level of a commutative
  group scheme, the corresponding point of the kernel of multiplication by `n`, composed with
  the kernel inclusion, is the underlying section of `y`.

## The proof

1. *Geometric point and the point over `L'`.* Let `Ω` be the algebraic closure of `L` and
   `s = Tate.PrimeAdic.closurePoint L : Spec Ω ⟶ Spec L`. The fibres of finite étale covers
   at `s` are finite (`geometricFiberFinite s`). An `L`-embedding `L' → Ω`
   (`IsAlgClosed.lift`) gives `y₀ : Spec Ω ⟶ Spec L'` with
   `y₀ ≫ Spec.algebraMap L L' = s`. The morphism `Spec L' ⟶ Spec L` is finite (`L'` is a
   finite `L`-module). It is étale: `L'` is formally étale over `L` because it is separable
   (`Algebra.FormallyEtale.of_isSeparable`), and it is of finite presentation. So
   `Y' = cover (Spec.algebraMap L L')` is a finite étale cover of `Spec L`, and `y₀` is a
   point `p₀` of its fibre at `s`.
2. *The element of the Tate module.* By induction, `a (n + k) ^ (ℓ ^ k) = a n`, hence
   `a n ^ (ℓ ^ (ν + n)) = 1`. Let `x n = p₀ ≫ a n`, an `Ω`-point of `A`, and
   `t n = x n ^ (ℓ ^ ν)`. Then `t n` lies in the `ℓ ^ n`-torsion level, and
   `t (n + 1) ^ ℓ = t n` (from `a (n + 1) ^ ℓ = a n`, using
   `GroupScheme.Tate.PrimeAdic.toSection_transition_succ`). So the `t n` form an element `t`
   of the integral `ℓ`-adic Tate module `Tate.PrimeAdic.Integral A (Over.mk s) ℓ`.
3. *`t n` comes from `L'`.* The point of the torsion kernel `A[ℓ ^ n]` corresponding to
   `t n` is `p₀ ≫ K`, where `K` is the `L'`-point of `A[ℓ ^ n]` corresponding to
   `a n ^ (ℓ ^ ν)`. This is checked after composing with the kernel inclusion, a
   monomorphism, using `kernelLevelEquiv_symm_comp`.
4. *A power of every loop fixes `t`.* Let `g` be an element of the fundamental group. The
   fibre of `Y'` at `s` is finite, so `exists_pow_smul_eq` gives `N > 0` with
   `g ^ N • p₀ = p₀`. The map `K` is a morphism of finite étale covers from `Y'` to the torsion
   cover `Tate.torsionCover torsionFiniteEtale A (ℓ ^ n) _ _`. By naturality of the action
   (`smul_naturality`), `g ^ N` fixes `p₀ ≫ K`. By `Tate.kernelPoint_levelMonodromy`, the
   level monodromy of `g ^ N` acts on kernel points by the fibre action, so it fixes `t n`
   for every `n`. Hence `Tate.PrimeAdic.monodromyMap … (g ^ N) t = t`.
5. *Unipotence: every loop fixes `t`.* The hypothesis on `A`, applied at `Ω` and `s`, makes
   `ρ g - 1` nilpotent on the rational Tate module, where `ρ` is
   `Tate.PrimeAdic.rationalMonodromyRepresentation`. The Library lemmas
   `RationalTorsionMonodromy.rationalMonodromyRepresentation_toLinearMap` (`ρ g` is the scalar
   extension of the integral monodromy) and `RationalTorsionMonodromy.monodromyMap_pow`,
   together with `LinearMap.baseChange_pow`, show that `(ρ g) ^ N` fixes the image `1 ⊗ t`
   of `t`. By `apply_eq_of_pow_apply_eq` (over `ℚ_[ℓ]`, of characteristic zero), `ρ g` fixes
   `1 ⊗ t`. The map from the integral to the rational Tate module is injective
   (`GroupScheme.Tate.PrimeAdic.toRational_injective`), so the integral monodromy of `g` fixes
   `t`.
6. *Descent to `L`.* Let `n = ν + r` and let `k` be the point of `A[ℓ ^ n]` over `s`
   corresponding to `t n`. Evaluating step 5 at level `n` and using
   `Tate.kernelPoint_levelMonodromy` shows that `k` is fixed by the whole fundamental group.
   The Library construction `sectionOfFixedGeometricLift` gives a section `σ` of the torsion
   cover over `Spec L` with `s ≫ σ = k`. Let `b = σ ≫ ι`, where `ι` is the inclusion of
   `A[ℓ ^ n]` into `A`; it is an `L`-point of `A`. To show that its restriction to `L'` is
   `a r`, it suffices to compare after precomposing with `y₀`, an epimorphism
   (`RationalTorsionMonodromy.epi_of_spec_field`). There both sides equal `p₀ ≫ a r`:
   `s ≫ σ ≫ ι = k ≫ ι` is the section `t n = (p₀ ≫ a (ν + r)) ^ (ℓ ^ ν)`, which equals
   `p₀ ≫ a (ν + r) ^ (ℓ ^ ν) = p₀ ≫ a r`.

## Sources

The argument follows the one on the statement page, which descends the Galois action on
`ℓ`-power torsion as in the proof of the Galois criterion of semistable reduction
(A. Grothendieck, SGA 7 I, Exposé IX, Corollaire 3.8) and in Bosch, Lütkebohmert and
Raynaud, *Néron Models* (1990), §7.3–7.4. The implemented proof replaces the Galois group by
the finite étale fundamental group at the geometric point given by the algebraic closure.
In place of the coset argument for the open subgroup fixing `L'`, it uses the finite orbit
of the point `p₀` of the cover `Spec L'`.
