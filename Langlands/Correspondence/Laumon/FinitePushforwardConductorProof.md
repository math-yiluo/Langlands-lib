# Ranks and conductors under finite pushforward of curves

Module `Langlands.Correspondence.Laumon.FinitePushforwardConductorProof`, namespace
`Langlands.Henniart.Laumon`. It proves

`theorem finitePushforwardConductor : FinitePushforwardConductorStatement.{u}`,

the statement in [`Langlands.Correspondence.Laumon.EulerPoincare`](EulerPoincare.md)
(M. Raynaud, *Caractéristique d'Euler–Poincaré d'un faisceau et cohomologie des variétés
abéliennes*, Séminaire Bourbaki 286 (1965), §1, Prop. 1(c), p. 131, and §4, Lemmes 1–2,
pp. 133–134; J.-P. Serre, *Local Fields*, VI §2, Prop. 4 and its corollary, p. 101).

## Statement

Let `k` be a finite field and `ℓ` a prime with `ℓ ≠ char k`. Let `X` and `Y` be integral curves
over `k`, smooth of relative dimension `1`, separated and of finite type, and let `f : Y → X` be
a finite morphism over `k` mapping the generic point to the generic point, with `K(Y)/K(X)`
separable of degree `n`. Write `f_* = f_!` for `boundedConstructibleLowerShriek ℓ f`,
`δ_y = curveDifferentExponent f y`, `e_y = f.ramificationIndex y` and `deg z` for the degree over
`k` of a closed point `z`. For every bounded constructible complex `K` on `Y` with `ℚ̄_ℓ`
coefficients and every closed point `x` of `X`, with sums over the closed points `y` of `Y` above
`x`:

1. `r(f_*K) = n r(K)` (`genericRank`);
2. `deg x · r_x(f_*K) = Σ_y deg y · r_y(K)` (`stalkRank`);
3. `deg x · s_x(f_*K) = Σ_y deg y · (s_y(K) + (δ_y + 1 − e_y) r(K))` (`localSwanTerm`);
4. `deg x · a_x(f_*K) = Σ_y deg y · (a_y(K) + δ_y r(K))` (`totalConductor`);
5. `χ_c(X_k̄, f_*K) = χ_c(Y_k̄, K)` (`compactEulerCharacteristic`).

If moreover `X` is proper over `k`, then `δ_y` is nonzero for only finitely many closed points
`y` and `χ_c(Y_k̄, ℚ̄_ℓ) = n χ_c(X_k̄, ℚ̄_ℓ) − Σ_y deg y · δ_y`.

## Proof

`finitePushforwardConductorReduction`
([`FinitePushforwardConductorReduction`](FinitePushforwardConductorReduction.md)) proves the
implication

`LocalTermsStatement → FinitePushforwardSwanStatement → FinitePushforwardRiemannHurwitzStatement →
FinitePushforwardConductorStatement`.

The theorem applies it to three proofs in the Library:

- `localTermsStatement : LocalTermsStatement` ([`LocalTermsProof`](LocalTermsProof.md)), the
  well-definedness of the local terms of Laumon 1987, (2.2.1);
- `finitePushforwardSwan : FinitePushforwardSwanStatement`
  ([`FinitePushforwardSwanProof`](FinitePushforwardSwanProof.md)), item 3;
- `finitePushforwardRiemannHurwitz : FinitePushforwardRiemannHurwitzStatement`
  ([`FinitePushforwardRiemannHurwitzProof`](FinitePushforwardRiemannHurwitzProof.md)), the
  Riemann–Hurwitz clause for proper `X`.

The remaining items are proved inside `finitePushforwardConductorReduction`. Items 2 and 5 are
`degreeOver_mul_stalkRank_lowerShriek` and `compactEulerCharacteristic_lowerShriek`
([`QuasiFiniteLowerShriekRanks`](QuasiFiniteLowerShriekRanks.md)). Item 1 follows from item 2
at a closed point over which `f` is unramified and all cohomology sheaves of `K` and `f_!K` are
lisse, using `LocalTermsStatement` and the fundamental identity `Σ_y e_y deg y = n deg x`.
Item 4 follows from items 1–3 and the fundamental identity.

The theorem depends only on the axioms `propext`, `Classical.choice` and `Quot.sound`.
