# Transport of ramification groups along isomorphisms of local fields

Lean module: `Langlands.LocalFactor.Ramification.Herbrand.SemilinearTransport`
(namespace `Langlands.Ramification.Local`).

## Setting

`K` and `K'` are nonarchimedean local fields (`IsNonarchimedeanLocalField`), with separable
closures `Ω` and `Ω'`. The data are

- a ring isomorphism `τ₀ : K ≃+* K'` preserving the valuation relation,
  `hv : ∀ a b, τ₀ a ≤ᵥ τ₀ b ↔ a ≤ᵥ b`;
- a ring isomorphism `τ : Ω ≃+* Ω'` lying over it,
  `hτ : ∀ x : K, τ (algebraMap K Ω x) = algebraMap K' Ω' (τ₀ x)`;
- a group isomorphism `c : (Ω ≃ₐ[K] Ω) ≃* (Ω' ≃ₐ[K'] Ω')` with
  `hc : ∀ σ x, c σ (τ x) = τ (σ x)`, that is, `c σ = τ σ τ⁻¹`.

The ramification groups of Serre, *Local Fields*, IV §§1 and 3, are defined from the
valuations alone, so such a `c` carries them to each other. The module proves this for the
Library's groups: the finite upper groups `localUpperRamificationGroup`, the absolute upper
groups `localAbsoluteUpperRamificationGroup`, wild inertia `localWildInertia`, and the
closure of every subgroup supremum `⨆ v, ⨆ (_ : p v), G^v` of absolute upper groups.

## Main results

- `semilinearAutCongr_mem_localUpperRamificationGroup_iff`. Let `L / K` and `L' / K'` be
  finite extensions and `ρ : L ≃+* L'` a ring isomorphism over `τ₀`. Conjugation by `ρ`
  (`semilinearAutCongr τ₀ ρ hρ`, the group isomorphism `σ ↦ ρ σ ρ⁻¹`) maps `σ` into the finite
  upper group of `L' / K'` at `v` if and only if `σ` lies in the finite upper group of
  `L / K` at `v`, for every real `v`.
- `semilinear_mem_localAbsoluteUpperRamificationGroup_iff`: `c σ ∈ G'^v ↔ σ ∈ G^v` for the
  absolute upper groups, and `map_localAbsoluteUpperRamificationGroup_of_semilinear`: the
  image of `G^v` under `c` is `G'^v`.
- `map_closure_iSup_localAbsoluteUpperRamificationGroup_of_semilinear`: for every predicate
  `p` on the reals, `c` maps the closure of the subgroup supremum `⨆ v, ⨆ (_ : p v), G^v`
  onto the closure of the corresponding subgroup supremum `⨆ v, ⨆ (_ : p v), G'^v` for
  `Ω' / K'`. This includes predicates with no witness, where both suprema are the trivial
  subgroup. The cases `p = (0 < ·)` (wild inertia,
  `map_localWildInertia_of_semilinear`) and `p = (u < ·)` (the right limits `G^{u+}`) are
  used by `Langlands.Correspondence.Laumon.SlopeInvariance`.
- `semilinearGaloisHomeomorph`: `c` is a homeomorphism for the Krull topologies
  (`continuous_of_semilinear`), so it carries closures of subgroups to closures of their
  images (`map_topologicalClosure_of_semilinear`).

## Proof (as implemented)

1. **Conjugation** (section `Conjugation`). For field extensions `L / K`, `L' / K'` and a
   ring isomorphism `ρ` over `τ₀`, `semilinearConj τ₀ ρ hρ σ = ρ ∘ σ ∘ ρ⁻¹` is a
   `K'`-automorphism of `L'` (by `symm_algebraMap_of_semilinear`, `ρ⁻¹` lies over `τ₀⁻¹`),
   and `semilinearAutCongr` packages it as a group isomorphism.
2. **Intermediate fields** (section `Fields`). `semilinearMapIntermediateField` is the image
   `τ(E)` of an intermediate field `E` of `Ω / K`, as the set of `y` with `τ⁻¹ y ∈ E`.
   `semilinearRestrict` is the induced ring isomorphism `E ≃+* τ(E)`. Finite dimension and
   the Galois property pass to `τ(E)` by Mathlib's `Module.Finite.of_equiv_equiv` and
   `IsGalois.of_equiv_equiv`. This gives `semilinearMapFiniteGalois` and its inverse
   construction `semilinearComapFiniteGalois`.
3. **Integers** (section `Integers`). For a finite extension `L / K`, an element `x` lies in
   the integer ring of the spectral realization `localTopologicalData K L` if and only if all
   coefficients of its minimal polynomial over `K` satisfy `≤ᵥ 1`
   (`mem_localTopologicalData_integers_iff`). The proof identifies the integer ring with the
   closed unit ball of the spectral norm and applies Mathlib's `spectralValue_le_one_iff`.
4. **Finite transport** (section `FiniteTransport`). The minimal polynomial of `ρ x` over `K'`
   is the image under `τ₀` of that of `x` (`minpoly_semilinear`, from
   `minpoly.map_eq_of_equiv_equiv`). As `τ₀` preserves `≤ᵥ`, step 3 shows that `ρ` matches the
   integer rings (`semilinear_mem_integers_iff`), giving the ring isomorphism
   `semilinearIntegerEquiv`. It intertwines the action of `σ` with that of its conjugate
   (`semilinearIntegerEquiv_smul`). The transport lemmas
   `HerbrandBridge.mem_lowerRamificationGroup_iff_of_equivariant` and
   `HerbrandBridge.lowerRamificationCard_of_equivariant` of
   `Langlands.LocalFactor.Ramification.Herbrand.QuotientProof` then match the lower
   ramification groups and their orders (`semilinearAutCongr_mem_lowerRamificationGroup_iff`,
   `lowerGroupOrder_semilinear`), and so also the integer-indexed lower groups, which are the
   whole group at negative indices (`semilinearAutCongr_mem_lowerRamificationGroupInt_iff`).
   The Herbrand function `φ` is the identity for `u ≤ 0` (`herbrandPhi_of_nonpos`) and is
   given by the lower group orders for `u ≥ 0` (`herbrandPhi_floor`), so `φ` agrees on both
   sides (`herbrandPhi_semilinear`); as `φ` is strictly increasing and `ψ` is its inverse,
   `ψ` agrees too (`herbrandPsi_semilinear`). The upper group at `v` is the integer-indexed
   lower group at `⌈ψ(v)⌉` (`upperRamificationGroup_eq_lower`), which gives the finite
   result.
5. **Restrictions** (section `Galois`). For a finite Galois subextension `L'` of `Ω' / K'`,
   the restriction of `c σ` to `L'` is the conjugate, by `τ` restricted to
   `τ⁻¹(L') → L'`, of the restriction of `σ` to `τ⁻¹(L')`
   (`absoluteFiniteRestriction_semilinear`).
6. **Absolute groups** (section `Absolute`). The absolute upper group is the intersection of
   the preimages of the finite upper groups under restriction
   (`mem_localAbsoluteUpperRamificationGroup_iff`). Steps 4 and 5 give
   `σ ∈ G^v → c σ ∈ G'^v` (`apply_mem_localAbsoluteUpperRamificationGroup`). The converse is
   the same implication for `τ⁻¹`, `τ₀⁻¹` and `c⁻¹` (`symm_vle_iff_of_semilinear`,
   `symm_apply_of_semilinear`).
7. **Continuity** (section `Galois`). A basic neighbourhood of `1` in `Ω' ≃ₐ[K'] Ω'` contains
   the fixing group of a finite subextension `E'`
   (`krullTopology_mem_nhds_one_iff`). Its preimage under `c` contains the fixing group of
   the finite subextension `τ⁻¹(E')`, so `c` is continuous at `1` and hence continuous.
   The same argument for `c⁻¹` gives the homeomorphism.

## Sources

Jean-Pierre Serre, *Local Fields*, GTM 67, Springer (1979), Chapter IV, §1 (lower numbering)
and §3 (upper numbering, pp. 73–77). The module formalizes the transport of structure
implicit there: the ramification groups depend only on the valued fields.

## Dependencies

The module imports `Langlands.LocalFactor.Ramification.Herbrand.GeneralAbsolute` and
`Langlands.LocalFactor.Ramification.Herbrand.QuotientProof`. Its declarations depend only on
`propext`, `Classical.choice` and `Quot.sound`.
