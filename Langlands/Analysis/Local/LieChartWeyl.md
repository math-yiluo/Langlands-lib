# Weyl's integration formula for the Lie orbit map of one centralizer

The module `Langlands.Analysis.Local.LieChartWeyl` globalizes the local pushforward
`exists_lieOrbitMap_localPushforward` of `Langlands.Analysis.Local.LieChartLocal` to Weyl's
integration formula over the transversally regular part of one centralizer. As there, `F` is a
complete, proper, ultrametric nontrivially normed field, `R` a finite-dimensional, complete,
ultrametric normed `F`-algebra, `γ` a unit in regular position, `T = torusGroup γ`,
`C = centralizerAlg F γ` (assumed commutative, hypothesis `hcomm`), `V` the image of the adjoint
defect (the transverse space), and `lieOrbitMap hcomm : (T g, y) ↦ g⁻¹ y g`.

## Conjugation

`unitConj_mul_apply`, `unitConj_map_mul`, `unitConj_inv_apply_unitConj`,
`unitConj_apply_unitConj_inv`, `unitConj_commute` and `unitConj_eq_self_of_commute` are the
elementary identities of conjugation `unitConj g x = g⁻¹ x g`: it is multiplicative, reverses the
order of composition, is inverted by `unitConj g⁻¹`, preserves commuting pairs, and fixes the
elements commuting with `g`.

## Transversal regularity and the normalizer

- `mem_centralizerAlg_of_commute`: if `y ∈ C` is transversally regular, every `x ∈ R` commuting
  with `y` lies in `C`. Write `x = v + c` with `v ∈ V`, `c ∈ C` (regular position); since `C` is
  commutative, `transverseAd y v = x y − y x = 0`, so `v = 0`.
- `isTransverselyRegular_of_forall_commute`: conversely, if every element commuting with `y ∈ C`
  lies in `C`, then `y` is transversally regular: the kernel of `transverseAd y` lies in
  `V ∩ C = 0`, and an injective endomorphism of the finite-dimensional space `V` is bijective.
  So `y` is transversally regular exactly when its commutant in `R` is `C`.
- `cartanNormalizer F γ`: the units `n` with `n⁻¹ C n ⊆ C` and `n C n⁻¹ ⊆ C`;
  `mem_cartanNormalizer` unfolds membership, and `torusGroup_le_cartanNormalizer` shows
  `T ≤ cartanNormalizer F γ`.
- `transverseRegularSet F γ ⊆ C` is the set of transversally regular points and
  `lieRegularSource F γ = LeftQuotient T × transverseRegularSet F γ`, as a subset of
  `LeftQuotient T × C`.
- `card_fiber_lieOrbitMap`: every fiber of the Lie orbit map on `lieRegularSource F γ` has
  `((torusGroup γ).subgroupOf (cartanNormalizer F γ)).index` elements. For the point
  `(T g₀, y₀)` the map `n ↦ (T n⁻¹ g₀, n⁻¹ y₀ n)` from the normalizer descends to a bijection
  from the cosets `n (T ∩ N)` onto the fiber. Surjectivity: if `g⁻¹ y g = g₀⁻¹ y₀ g₀` then
  `n = g₀ g⁻¹` conjugates `y₀` to `y`, and `n` normalizes `C` because conjugates of elements
  of `C` commute with `y` or `y₀`, whose commutants are `C`.

## The weight

- `map_addHaar_eq_self_of_norm_eq`: a norm-preserving linear endomorphism of a
  finite-dimensional normed space fixes every additive Haar measure (it is bijective, and the
  scaling factor is computed on the unit ball, which is its own preimage).
- `transverseAd_eq_add`: `transverseAd` is additive in the point of the centralizer.
- `eventually_map_transverseAd`: near a transversally regular `y₀`, every `y` is transversally
  regular and `transverseAd y` scales additive Haar measure on `V` as `transverseAd y₀` does.
  Indeed `transverseAd y = transverseAd y₀ ∘ (1 + S)` with
  `S = (transverseAd y₀)⁻¹ ∘ transverseAd (y − y₀)` of operator norm `< 1`, and `1 + S` preserves
  norms because the norm is ultrametric.
- `transverseScale y`: the ratio `addHaar.map (transverseAd y) (B) / addHaar (B)` for the closed
  unit ball `B` of `V`. `map_transverseAd_eq_smul`: at a transversally regular `y` it is
  positive and finite and `addHaar.map (transverseAd y) = transverseScale y • addHaar`
  (`isAddHaarMeasure_map_transverseAd`: the pushforward is a Haar measure).
- `eventually_transverseScale_eq`, `isOpen_transverseRegularSet`: the regular set is open and the
  scale is locally constant on it.
- `transverseWeight F γ`: `(transverseScale y)⁻¹` on the regular set and `0` elsewhere;
  `measurable_transverseWeight`.

## The formula

`map_withDensity_lieOrbitMap`: for a compatible quotient measure `ν` on `LeftQuotient T`, an
additive Haar measure `μC` on `C`, a conjugation-invariant additive Haar measure `μR` on `R`, and
finite index of `T` in `cartanNormalizer F γ`, there is a constant `0 < K < ∞` with

`((ν.prod μC).withDensity (fun p => transverseWeight F γ p.2)).map lieOrbitMap = (index * K) • μR.restrict (lieOrbitMap '' lieRegularSource F γ)`.

`lintegral_lieOrbitMap` is the same identity for a measurable `f : R → [0, ∞]`:

`∫⁻ p, transverseWeight F γ p.2 * f (lieOrbitMap p) ∂(ν.prod μC) = index * K * ∫⁻ x in lieOrbitMap '' lieRegularSource F γ, f x ∂μR`.

Proof: the weighted measure lives on `lieRegularSource F γ` because the weight vanishes off it
(`withDensity_indicator`), so it is the pushforward of its restriction to the open subtype.
Around a point `(T g₀, y₀)` of the subtype, take the patch `W` of
`exists_lieOrbitMap_localPushforward` inside the neighbourhood on which the scale equals its
value `c` at `y₀` (`eventually_transverseScale_eq`). There the weight is the constant `c⁻¹`,
so the Lie orbit map pushes the weighted measure on `W` to `c⁻¹ (K c) μR = K μR` restricted
to the image, and it is an open, hence measurable, embedding of `W`. The subtype is second
countable, hence Lindelöf, and every fiber has `index` points (`card_fiber_lieOrbitMap`), so
`Langlands.Analysis.map_eq_smul_restrict_range_of_locally` gives the global identity.

## Origin

This is Weyl's integration formula on the Lie algebra for the conjugates of one Cartan
subalgebra (Harish-Chandra, *Admissible invariant distributions on reductive p-adic groups*,
with notes by S. DeBacker and P. J. Sally, Jr., University Lecture Series 16, AMS, 1999, §1.3,
Lemma 1.8, printed p. 8): `∫ f(X) dX = Σᵢ cᵢ ∫_{hᵢ} |η(Hᵢ)| dHᵢ ∫_{G/Aᵢ} f(x.Hᵢ) dx*`, here
with the quotient by the full centralizer torus `T` instead of its split component, so that the
factor `index` (the order of the Weyl group `N(C)/T` of `C`) appears on the image side, and with
the weight `transverseWeight = |det transverseAd|`, which is `|η|` when `C` is a Cartan
subalgebra. The proof is an internal derivation from the local pushforward and the Library's
countable branch gluing.
