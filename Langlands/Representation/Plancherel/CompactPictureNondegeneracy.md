# Nondegeneracy of the compact-picture duality pairing

This module proves that the compact-picture duality pairing of a parabolically
induced representation with the induced representation of the contragredient is
nondegenerate in each argument. It also proves that every linear form on the
sections fixed by a compact open subgroup, when these form a finite-dimensional
space, is the pairing with a fixed section of the contragredient. The tool is an
explicit test section supported on a double coset `(P ∩ K) Q`.

## Setting

`G` is a topological group with a semidirect decomposition `P = M ⋉ U`
(`h : IsSemidirectDecomposition P M U`), `K` an open subgroup of `G` and `A` a
smooth complex representation of `M`. The compact picture
`CompactInductionPicture h K A` consists of the smooth functions `φ : K → A`
with `φ(p k) = σ(p) φ(k)` for `p ∈ P ∩ K`, where `σ` is `A` inflated to `P`
through the projection `P → M` (`compactPictureInducingRepresentation h K A`);
`K` acts by right translation (`compactPictureAction h K A`).

For the nondegeneracy statements, `G` is a nonarchimedean group with a Borel
measurable structure, `K` is compact (`hK`), and the projection `P → M` is
continuous (`hm`). The pairing is

`⟨φ, φ̌⟩ = compactPictureDualPairing h K hK A φ φ̌ = ∫_K φ̌(k)(φ(k)) dμ_K(k)`,

where `μ_K = CompactInduction.measure K hK` is the Haar probability measure on
`K`. For an open subgroup `Q` of `K`, `compactTestSupport P K Q` is the open
set `(P ∩ K) Q ⊆ K`.

## Results

### Test sections

- `compactTestSection h K A Q x hQ hx`: for an open subgroup `Q` of `K` and a
  vector `x` with `σ(p) x = x` for all `p ∈ P ∩ Q` (`hx`), the section equal
  to `σ(p) x` at `p q` (`p ∈ P ∩ K`, `q ∈ Q`) and to `0` off `(P ∩ K) Q`.
  The value at `k` is the function `compactTestValue`; `compactTestValue_aux`
  shows that it does not depend on the decomposition `k = p q`, and
  `compactTestValue_covariant`, `compactTestValue_mul_right` give the
  covariance under `P ∩ K` and the right invariance under `Q` that make it a
  smooth section.
- `compactTestSection_eval_of_mem`, `compactTestSection_eval_eq_zero`,
  `compactTestSection_eval_mul`: the section equals `x` on `Q`, vanishes off
  `(P ∩ K) Q` and is right invariant under `Q`.
- `exists_compactPicture_fixed`: every vector `x` of `A` is fixed by `σ` on
  `P ∩ Q` for some open subgroup `Q` of `K`. (Smoothness of `A` gives an open
  subgroup of `M` fixing `x`; its preimage in `P` is open since the projection
  is continuous, and a nonarchimedean group has open subgroups inside every
  neighbourhood of `1`.)

### Pairing with a test section

- `compactPictureDualPairing_eq_of_test_left`: if `φ` equals `x` on `Q` and
  vanishes off `(P ∩ K) Q`, and `φ̌` is right invariant under `Q`, then
  `⟨φ, φ̌⟩ = μ_K((P ∩ K) Q) · φ̌(1)(x)`. This is the mirror image of
  `compactPictureDualPairing_eq_of_test` (module `CompactPictureTestPairing`),
  where the test section is in the contragredient argument. Proof: on
  `p q` the integrand is `σ̌(p) φ̌(1)` paired with `σ(p) x`, which is `φ̌(1)(x)`;
  off `(P ∩ K) Q` it is `0`.
- `compactTestSupport_measure_ne_zero`: `μ_K((P ∩ K) Q) ≠ 0`, because
  `(P ∩ K) Q` is a nonempty open subset of `K` and a Haar measure charges
  nonempty open sets.

### Nondegeneracy

- `eval_compactPictureAction_one`, `exists_eval_ne_zero`,
  `exists_eval_mul_right`: the value of `k · φ` at `1` is `φ(k)`; a nonzero
  section takes a nonzero value; a smooth section is right invariant under an
  open subgroup of `K`.
- `compactPicture_eq_zero_of_pairing_right`: a section `φ̌` of the
  contragredient with `⟨φ, φ̌⟩ = 0` for every `φ` is `0`. Proof: if
  `φ̌(k₀) ≠ 0`, then `ψ̌ = k₀ · φ̌` also pairs to zero with every section, by
  invariance of the pairing under the diagonal action of `K`
  (`compactPictureDualPairing_compactPictureAction`, module
  `CompactFamilyTestDual`), and `ψ̌(1)(a) ≠ 0` for some `a ∈ A`. Choose an
  open subgroup `Q` of `K` under which `ψ̌` is right invariant and such that
  `a` is fixed by `σ` on `P ∩ Q`; the test section `φ` with value `a` gives
  `0 = ⟨φ, ψ̌⟩ = μ_K((P ∩ K) Q) · ψ̌(1)(a) ≠ 0`.
- `compactPicture_eq_zero_of_pairing_left`: a section `φ` with
  `⟨φ, φ̌⟩ = 0` for every `φ̌` is `0`. The proof is the same, with the roles
  exchanged and `compactPictureDualPairing_eq_of_test` in place of the left
  version; the needed nonzero smooth linear form on `A` comes from
  `exists_smoothDual_ne_zero` (module `CompactPairingDuality`), which uses that
  `M` is closed (it follows from `hP : IsClosed P` and `hm`) and `T2Space G`.

### Averages over `Q ∩ K` and fixed dual sections

Here `Q` is an open subgroup of `G` and `CompactFixedVectors h K A Q` (module
`CompactIntertwiningCompression`) is the space of sections fixed by
`Q ∩ K = compactFixedSubgroup K Q`.

- `compactFixedOpenSubgroup K Q`: `Q ∩ K` as an open subgroup of `K`;
  `isCompact_compactFixedOpenSubgroup`: it is compact when `K` is.
- `compactFixedAverage h K hK Q A`: the average over `Q ∩ K`
  (`Compact.averageMap` for the right action of `K`), a linear map from
  sections to sections. `compactFixedAverage_mem`: its values are fixed by
  `Q ∩ K`; `compactFixedAverage_of_mem`: it is the identity on fixed sections;
  `map_compactFixedAverage`: a linear form invariant under `Q ∩ K` takes the
  same value at a section and at its average.
- `compactPictureDualPairing_compactFixedAverage_left` and
  `compactPictureDualPairing_compactFixedAverage_right`: pairing with a fixed
  section on the other side does not see the average.
- `exists_compactFixed_dual`: if `W = CompactFixedVectors h K A Q` is
  finite-dimensional, then for every linear form `f` on `W` there is a section
  `b` of the contragredient fixed by `Q ∩ K` with `⟨s, b⟩ = f(s)` for all
  `s ∈ W`. Proof: let `T` send a fixed dual section `b` to the linear form
  `s ↦ ⟨s, b⟩` on `W`. If `s ∈ W` pairs to zero with all fixed dual sections,
  then, since `⟨s, φ̌⟩ = ⟨s, average of φ̌⟩`, it pairs to zero with all dual
  sections, so `s = 0` by nondegeneracy in the first argument. Hence the
  range of `T` has zero annihilator in `W`, and since `W` is
  finite-dimensional the range of `T` is all of the dual of `W`
  (`Subspace.dualCoannihilator_dualAnnihilator_eq`).
- `exists_compactFixed_dualFamily`: under the same finiteness, there are a
  natural number `r`, fixed sections `u₁, …, u_r`, linear forms
  `c₁, …, c_r` on all sections and fixed sections `b₁, …, b_r` of the
  contragredient with `average(s) = ∑ⱼ cⱼ(s) uⱼ` and `⟨s, bⱼ⟩ = cⱼ(s)` for
  every section `s`. Here `uⱼ` is a basis of `W`, `cⱼ` the `j`-th coordinate
  of the average, and `bⱼ` represents the `j`-th coordinate form by
  `exists_compactFixed_dual`; `⟨s, bⱼ⟩ = ⟨average(s), bⱼ⟩` because `bⱼ` is
  fixed.

## Source

The results establish standard facts about induction over a nonarchimedean
group. The pairing between `Ind_P^G A` and `Ind_P^G A^∨` is nondegenerate, and
linear forms on fixed vectors are represented by fixed vectors of the
contragredient. The proof uses explicit test sections in the compact picture.
For the induced pairing in the weak constant term computation, see Waldspurger,
*La formule de Plancherel pour les groupes p-adiques d'après Harish-Chandra*
(2003), `waldspurger-2003-plancherel`, SHA-256
`4b6a6162cd0b3863703fb2f65d1698f926caf813114917f2084c16e38f2e30f7`, V.1.1 (4), printed p. 292
(one-based PDF p. 58). The computation there
uses a dual section supported in `P'(Ū' ∩ K)`.
