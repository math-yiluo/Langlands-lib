# Rational prime-adic Tate maps of homomorphisms with a quasi-section

The module `Langlands/AbelianScheme/Tate/RationalPrimeQuasiSection.lean`
proves two facts about the rational prime-adic Tate maps
`Tate.PrimeAdic.rationalMap T p f : V_p(A)(T) →ₗ[ℚ_p] V_p(B)(T)` of
`Langlands/AbelianScheme/Tate/AbelianPrimeAdic.lean`, for abelian schemes
`A` and `B` over a scheme `S`, a test object `T : Over S` and a prime `p`.
No hypothesis that `p` is invertible on `S` is needed.

## `rationalMap_nsmul`

For a natural number `n` and a homomorphism `f : A ⟶ B`,

`rationalMap T p (n • f) = n • rationalMap T p f`.

Proof: `rationalMap_add` says that `rationalMap T p` is additive, so it is
the underlying function of an additive monoid homomorphism
(`AddMonoidHom.mk'`), and additive monoid homomorphisms commute with
natural multiples (`map_nsmul`).

## `rationalMap_surjective_of_comp_eq_nsmul`

For homomorphisms `f : A ⟶ B` and `g : B ⟶ A` and a natural number `n` with
`0 < n` and `g ≫ f = n • 𝟙 B`, the map `rationalMap T p f` is surjective.

Proof: given `y` in the rational Tate module of `B`, the preimage is
`x = rationalMap T p g (n⁻¹ • y)`, where `n` is viewed in `ℚ_p` and is
nonzero because `n > 0`. By `rationalMap_comp` (`rationalMap` turns
`g ≫ f` into the composite of linear maps `rationalMap T p f ∘
rationalMap T p g`) and the hypothesis,

`rationalMap T p f x = rationalMap T p (n • 𝟙 B) (n⁻¹ • y)`.

By `rationalMap_nsmul` and `rationalMap_id` this is `n • (n⁻¹ • y)`; the
natural multiple is rewritten as the scalar multiple by `(n : ℚ_p)`
(`Nat.cast_smul_eq_nsmul`), and `n * n⁻¹ = 1` gives `y`.

Combined with the proposition
`Langlands.AbelianScheme.SurjectiveHomQuasiSectionStatement` (which the
module does not prove), this gives that a surjective homomorphism of
abelian varieties over a field induces a surjection of rational `p`-adic
Tate modules at every test object, for every prime `p`.
