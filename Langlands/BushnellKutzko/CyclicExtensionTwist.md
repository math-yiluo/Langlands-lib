# Representations of `J · w^ℤ` lying over an irreducible representation of `J`

Module: `Langlands.BushnellKutzko.CyclicExtensionTwist`, namespace `Langlands.BushnellKutzko`.

This module holds three general lemmas. None of them mentions simple types. They are the
group-theoretic part of the comparison of two inducing representations of `Eˣ J` in
`Langlands.BushnellKutzko.MaximalSimpleTypeUnramifiedOrbitProof`.

## Setting

`G` is a group, `J ≤ H` are subgroups (`hJH : J ≤ H`), `ρ : Representation ℂ J W` and
`Λ : Representation ℂ H V` are complex representations. `TypeMaps hJH ρ Λ` is the space of
`J`-maps from `ρ` to the restriction `Λ ∘ (J ↪ H)`. It is defined in
`Langlands.Representation.Induction.CarayolSupport`.

## Restriction to `J` (`conjTypeMap`, `exists_bijective_typeMap`)

Fix `w ∈ H` normalizing `J` (`hn`). Fix a linear automorphism `T` of `W` with
`T (ρ j x) = ρ (w j w⁻¹) (T x)` for all `j ∈ J` (`hT`), so `T` is an equivalence from `ρ` to
its conjugate `j ↦ ρ (w j w⁻¹)`.

* `conjTypeMap hJH w hn T hT` is the linear operator `ψ ↦ Λ(w⁻¹) ∘ ψ ∘ T` on
  `TypeMaps hJH ρ Λ`. The private lemma `conj_isIntertwining` checks that the result is again
  a `J`-map. `conjTypeMap_apply` gives its value.
* `exists_bijective_typeMap`. Assume `W` and `V` are finite-dimensional, `ρ` and `Λ` are
  irreducible, every `h ∈ H` is `j * w ^ k` for some `j ∈ J` and `k ∈ ℤ` (`hdec`), and some
  `J`-map `φ₀ : ρ → Λ` is nonzero. Then there is a bijective `J`-map `ψ : ρ → Λ`. So the
  restriction of `Λ` to `J` is equivalent to `ρ`.

Proof. `TypeMaps hJH ρ Λ` is a nonzero finite-dimensional complex vector space, so
`conjTypeMap` has an eigenvector `ψ` (`Module.End.exists_eigenvalue`,
`HasEigenvalue.exists_hasEigenvector`). Write `c` for the eigenvalue, so
`Λ(w⁻¹) (ψ (T x)) = c • ψ x`. Then `c ≠ 0`, because `T` and `Λ(w⁻¹)` are bijective and
`ψ ≠ 0`. The range `R` of `ψ` is stable under `Λ(j)` for `j ∈ J`, because `ψ` is a `J`-map.
The eigenvalue equation shows that `R` is also stable under `Λ(w)` and `Λ(w⁻¹)`. The elements
`g` of `H` with `Λ(g) v ∈ R ↔ v ∈ R` for all `v` form a subgroup containing `J` and `w`, so by
`hdec` it is all of `H`. Hence `R` is a nonzero subrepresentation of `Λ`, and it is all of `V`
because `Λ` is irreducible. Finally, `ψ` is injective because `ρ` is irreducible and `ψ ≠ 0`
(`Representation.IsIrreducible.injective_or_eq_zero`).

In C. J. Bushnell and P. C. Kutzko, *The admissible dual of GL(N) via compact open subgroups*
(1993), (6.1.2)(i), printed p. 200, an irreducible representation of `Eˣ J` whose restriction
to `J` contains `λ` restricts to `Fˣ J` as `λ_ω`; in particular its restriction to `J` is `λ`.
The source deduces this from the existence of an extension of `λ_ω` to `Eˣ J`.
`exists_bijective_typeMap` proves the restriction to `J` directly by the eigenvector argument
above.

## Comparison by a character (`exists_twist_equiv`)

Let `J` be normal in `H` (`hJn : ∀ h : H, ∀ j ∈ J, h⁻¹ j h ∈ J`), let `V` be finite-dimensional,
and let `Λ : Representation ℂ H V` and `Λ' : Representation ℂ H V'`. Suppose the restriction
of `Λ` to `J` is irreducible and is equivalent, by `e`, to the restriction of `Λ'` to `J`.
Then there is a homomorphism `ξ : H →* ℂˣ` with `ξ = 1` on `J` such that the twist
`twist ξ Λ` (the action `h ↦ ξ(h) • Λ(h)`, from `Langlands.Representation.Twist.Definitions`)
is equivalent to `Λ'`.

Proof. For `h ∈ H`, the map `e⁻¹ ∘ Λ'(h) ∘ e ∘ Λ(h⁻¹)` is a `J`-endomorphism of `Λ|_J`; this
uses that `J` is normal in `H`. By Schur's lemma
(`Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed`) it is a
scalar `c(h)`. So `Λ'(h) (e v) = c(h) • e (Λ(h) v)`. Comparing both sides on a nonzero vector
shows that `c` is multiplicative, nonzero and equal to `1` on `J`. Then `ξ = c` as a
homomorphism into `ℂˣ`, and `e` itself is the equivalence `twist ξ Λ ≅ Λ'`.

This is the standard comparison of two extensions of the same irreducible representation of a
normal subgroup. Its counterpart in the source is BK93 (6.1.2)(ii) and its proof, which
describe the extensions of `λ_ω` from `Fˣ J` to `Eˣ J` as the twists `Λ ⊗ χ` by characters
`χ` trivial on `Fˣ J`.

## Extension of characters (`exists_monoidHom_comp_eq`)

Let `N : K →* A` be a homomorphism of groups with `A` commutative, and let `ξ : K →* ℂˣ` be
trivial on the kernel of `N`. Then `ξ = ψ ∘ N` for some `ψ : A →* ℂˣ`.

Proof. `ξ` descends to `K ⧸ ker N ≅ N.range`. The private lemma `pow_surjective_units`
shows that `ℂˣ` is divisible: every unit has a `k`-th root for each integer `k ≠ 0`, because
`ℂ` is algebraically closed. So `Additive ℂˣ` is an injective `ℤ`-module
(`Module.Baer.of_divisible`), and the character of `N.range` extends to `A`
(`Module.Baer.extension_property_addMonoidHom`).
