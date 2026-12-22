# Exactness of the inflation–restriction sequence (3.5) for `H¹(u → W, Z → G)`

Module: `Langlands.Endoscopy.Rigid.InflationRestrictionProof`.

The theorem `Langlands.Endoscopy.Rigid.inflationRestriction` proves
`Langlands.Endoscopy.Rigid.InflationRestrictionStatement` of
`Langlands/Endoscopy/Rigid/CohomologyStatement.lean`: for every extension `W` of `Γ = Gal(K/F)` by
`u` (`UExtension F K`), every group `G` with a Galois action and every central, Galois-stable
subgroup `Z`, the inflation `H¹(Γ, G) → H¹(u → W, Z → G)` (`inflation`, on classes with a locally
constant representative) is injective, and a class of `RigidH1 W G Z` has trivial restriction to
`u` (`restriction`) exactly when it lies in the image of inflation. This is the exactness of
Kaletha's sequence (3.5) at its first two terms (T. Kaletha, *Rigid inner forms of real and
p-adic groups*, Ann. of Math. 184 (2016), §3.3, (3.5), printed p. 573).

## Proof

The module proves five lemmas and assembles them.

- `inflateCocycle_rel_iff`: two Galois cocycles `c₁, c₂` are cohomologous exactly when their
  inflations `c_i ∘ (W → Γ)` are cohomologous on `W`. The relation on `W` is
  `c₂(p w) = a⁻¹ c₁(p w) (p w)(a)` for all `w ∈ W`, where `p : W → Γ` is the projection and
  `W` acts on `G` through `p`; since `p` is surjective this is the relation on `Γ` with the same
  element `a`.
- `inflation_injective`: `inflation` sends a class `x` to the class of the inflation of a chosen
  locally constant representative of `x`. If two classes have equal images, the chosen
  representatives have cohomologous inflations, hence are cohomologous by
  `inflateCocycle_rel_iff`, and the two classes agree.
- `cocycle_eq_of_proj_eq`: a cocycle `z` on `W` with `z(incl x) = 1` for all `x ∈ u` is constant
  on the fibres of `p`. If `p w₁ = p w₂`, then `w₁⁻¹ w₂` lies in `ker p`, which is the image of
  `u` (`UExtension.range_incl`), so `w₂ = w₁ · incl x` and the cocycle identity gives
  `z(w₂) = z(w₁) · w₁(z(incl x)) = z(w₁)`.
- `exists_inflateCocycle_eq`: a rigid cocycle `z` trivial on `u` is the inflation of a locally
  constant Galois cocycle. Choose a set-theoretic section `s` of `p` and put `c(σ) = z(s σ)`.
  By fibre constancy `c(p w) = z(w)` for all `w`, and since `s(στ)` and `s(σ) s(τ)` lie in the
  same fibre, the cocycle identity of `z` gives `c(στ) = c(σ) · σ(c(τ))`. For local constancy:
  `W` is compact and the Krull topology on `Γ` is Hausdorff (Mathlib's `krullTopology_t2`, the
  extension being algebraic), so the continuous surjection `p` is a quotient map
  (`Topology.IsQuotientMap.of_surjective_continuous`). For any set `S`, the preimage
  `p⁻¹(c⁻¹ S) = z⁻¹ S` is open because `z` is locally constant, hence `c⁻¹ S` is open.
- `restriction_eq_one_iff`: for a class represented by a rigid cocycle `z`, the restriction is
  the homomorphism `x ↦ z(incl x)`. If it is trivial, `exists_inflateCocycle_eq` gives a locally
  constant Galois cocycle `c` with inflation `z`; the class of `c` is a point of
  `LocallyConstantH1`, and its image under `inflation` is the class of the inflation of another
  representative of the class of `c`, which is cohomologous to `z` by `inflateCocycle_rel_iff`.
  Conversely, the restriction of an inflated cocycle `c ∘ p` to `u` is `x ↦ c(p(incl x)) = c(1)`,
  which is `1` (`UExtension.proj_incl`, `cocycle_one`).

The theorem `inflationRestriction` combines `inflation_injective` and `restriction_eq_one_iff`.
The centrality and Galois stability of `Z` enter only through the definition of `restriction`;
the argument does not use them otherwise.

Kaletha obtains (3.5) by specializing the inflation–restriction sequence of the homomorphism
`W → Γ`; the module carries out this specialization in degree one directly, for the nonabelian
cohomology sets of the Library.

## Axioms

`inflationRestriction` depends only on `propext`, `Classical.choice` and `Quot.sound`.
