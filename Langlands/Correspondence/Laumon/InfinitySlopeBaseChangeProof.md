# Proof that the slopes at `∞` do not change under a finite extension of the constants

Module `Langlands.Correspondence.Laumon.InfinitySlopeBaseChangeProof`. The theorem
`infinitySlopeBaseChange` proves `InfinitySlopeBaseChangeStatement` (module
`Langlands.Correspondence.Laumon.InfinityMonodromyProperties`) at its universe parameter: for
every finite field `k`, prime `ℓ` different from the characteristic of `k`, finite field `k₁`
with `[Algebra k k₁]`, bounded constructible complex `K` on the affine line
`A = (fourierLine k).left`, integer `n` and real `μ`,

```
finrank (slopeSummand (MonoidHom.id _)
    (infinityMonodromy k₁ ℓ (fourierBaseChange k ℓ k₁ K) n) μ) =
  finrank (slopeSummand (MonoidHom.id _) (infinityMonodromy k ℓ K n) μ).
```

The left side is computed with the upper ramification groups of
`Gal(k₁((t))^sep / k₁((t)))`, the right side with those of `Gal(k((t))^sep / k((t)))`, where
`t = 1/x`.

## Proof

1. `nonempty_equiv_infinityMonodromy_baseChange` (module
   `Langlands.Correspondence.Laumon.InfinityMonodromyBaseChange`) gives an equivalence `e` of
   representations of `Gal(k₁((t))^sep / k₁((t)))` from
   `infinityMonodromy k₁ ℓ (fourierBaseChange k ℓ k₁ K) n` to the restriction of
   `infinityMonodromy k ℓ K n` along `laurentGaloisMap k k₁`.
2. `slopeSummand_restrict_laurentGaloisMap` (module
   `Langlands.Correspondence.Laumon.LaurentConstantExtension`) states that this restriction has
   the same slope-`μ` summand as `infinityMonodromy k ℓ K n`, as a subspace of the common
   carrier: `k₁((t))` is unramified over `k((t))`, so `laurentGaloisMap k k₁` carries wild
   inertia and the groups `G^μ` and `G^{μ+}`, `μ > 0`, that define the slope summands of
   `Gal(k₁((t))^sep / k₁((t)))` onto those of `Gal(k((t))^sep / k((t)))`.
3. `slopeSummand_map_equiv` (module `Langlands.Correspondence.Laumon.LocalTermsSwan`) states
   that `e` maps the slope-`μ` summand of its source onto that of its target, and a linear
   equivalence preserves the dimension of a subspace (Mathlib's
   `LinearEquiv.finrank_map_eq`).

The proof uses no statement of the Library without proof.

## Mathematical context

Laumon (2.1.1), p. 151, introduces for a henselian trait the exact sequence
`1 → I → G → Gal(k̄ / k) → 1` of its Galois group `G` and inertia group `I`, and the upper
numbering filtration `I^{(λ)}`, `λ ≥ 0`, of `I` (after Serre, *Local Fields*, IV §3). His
Remarque (2.1.2.1), p. 152, identifies sheaves on the generic point of the trait with
`G`-modules through the fibre functor, and (2.1.2.4), p. 152, defines the slope decomposition.
The two comparisons used above are consequences proved in the Library, not quoted from Laumon:

- the local monodromy at `∞` of the pullback of `𝓗ⁿK` to `A_{k₁}` is the restriction of that of
  `𝓗ⁿK` to the open subgroup `Gal(k₁((1/x))^sep / k₁((1/x)))` (step 1);
- since `k₁((1/x))` is unramified over `k((1/x))` (Serre, *Local Fields*, III §5, Theorems 2
  and 3 and Remark 1, pp. 54–55), `laurentGaloisMap k k₁` carries wild inertia and the groups
  `G^μ` and `G^{μ+}`, `μ > 0`, of `k₁((1/x))` onto those of `k((1/x))` (step 2). This rests on
  the module `Langlands.LocalFactor.Ramification.Herbrand.UnramifiedExtension`, which proves,
  inside one separable closure, the image equalities for the upper groups `G^v` with `v > -1`
  and for the right limits `G^{v+}` with `v ≥ -1` (Serre, IV §1, Proposition 2, p. 62, and
  IV §3, pp. 73–75). At `v = -1` the upper group is the whole Galois group, so there the image
  is a proper subgroup when `k₁ ≠ k`.

## Axioms

`#print axioms infinitySlopeBaseChange` reports `[propext, Classical.choice, Quot.sound]`.

## Sources

- G. Laumon, *Transformation de Fourier, constantes d'équations fonctionnelles et conjecture de
  Weil*, Publ. Math. IHÉS 65 (1987), 131–210: (2.1.1), p. 151; Remarque (2.1.2.1) and
  (2.1.2.4), p. 152.
- Jean-Pierre Serre, *Local Fields*, GTM 67, Springer (1979): Chapter III, §5, Theorems 2 and 3
  and Remark 1, pp. 54–55; Chapter IV, §1, Proposition 2, p. 62, and §3, pp. 73–75.
