# Transport of Chevalley data along an equivalence of based root data

Module `Langlands.GroupScheme.SplitExistence.ChevalleyLieDataTransport`, namespace
`Langlands.GroupScheme.SplitExistence`.

The setting has types `J X Y J' X' Y' : Type u` with additive group structures on the lattices,
root data `P : RootDatum J X Y` and `P' : RootDatum J' X' Y'` with bases `b : P.Base` and
`b' : P'.Base`, an equivalence `e : RootPairing.Equiv P P'` (Mathlib) and a hypothesis

`hb : ∀ j, j ∈ b.support ↔ e.indexEquiv j ∈ b'.support`,

which says that `e` maps the simple indices of `b` onto those of `b'`. Nothing else is assumed.
The root data may be empty, reducible or non-reduced, as far as the structures
`ChevalleyLieData` and `ChevalleyData` allow. Only the comparison with `toChevalleyData` assumes
that `J` is finite, because `toChevalleyData` assumes it.

## The transport is a relabelling

Integral Chevalley data for `(P, b)` (the structures `ChevalleyLieData P b` and
`ChevalleyData P b` of the modules `ChevalleyLieData` and `ChevalleyData`) consist of integer
matrices indexed by roots and simple roots, together with a weight in `X` for each basis vector
of `ℤ^n`. The transport along `e` keeps every integer matrix. It changes only the labels:

- `n` is unchanged, so the transport acts on the same module `ℤ^n`;
- the weight of the basis vector `c` is `e.weightEquiv (D.wt c)`, its image under the lattice
  isomorphism `X ≃ X'`;
- the root operators of the root `j` of `P'` are those of the root `e⁻¹ j` of `P`:
  `e j k := D.e (e.indexEquiv.symm j) k`;
- the homomorphism `φ i R : SL₂(R) →* GL_n(R)` of a simple index `i` of `b'` is the homomorphism
  of the simple index `e⁻¹ i` of `b`. By `hb`, `e⁻¹ i` lies in `b.support`
  (`rootPairingEquiv_indexEquiv_symm_mem_support`);
- the linear form `ℓ : X' →+ ℤ` is `D.ℓ` composed with `e.weightEquiv.symm`.

So the transported data have the same integer matrices as `D`. Only the root indices and the
lattices are relabelled.

## Declarations

### Equivalences of root data

The proofs use the following lemmas about an equivalence `e : RootPairing.Equiv P P'`. Each is
derived from a field or lemma of Mathlib's `RootPairing.Equiv`.

- `rootPairingEquiv_weightEquiv_root`: `e (root j) = root (e j)`. This is Mathlib's
  `RootPairing.Hom.root_weightMap_apply`.
- `rootPairingEquiv_root_eq`: `root j' = e (root (e⁻¹ j'))`.
- `rootPairingEquiv_weightEquiv_symm_root`: `e⁻¹ (root j') = root (e⁻¹ j')`.
- `rootPairingEquiv_toLinearMap_coroot`: `⟨e x, j'^∨⟩ = ⟨x, (e⁻¹ j')^∨⟩`. It follows from
  Mathlib's `RootPairing.Equiv.toLinearMap_weightEquiv` (the weight and coweight maps are
  transposes of each other) and `RootPairing.Hom.coroot_coweightMap_apply`.
- `rootPairingEquiv_indexEquiv_reflectionPerm` and
  `rootPairingEquiv_indexEquiv_symm_reflectionPerm`: `e (s_i j) = s_{e i} (e j)` and
  `e⁻¹ (s_i j) = s_{e⁻¹ i} (e⁻¹ j)` for the reflection permutations `P.reflectionPerm`. Roots
  are injective, so the first statement follows from Mathlib's
  `RootPairing.Equiv.weightEquiv_reflection` (`e ∘ s_i = s_{e i} ∘ e` on `X`) and
  `RootPairing.root_reflectionPerm`.
- `rootPairingEquiv_closure_range_weightEquiv`: if weights `wt c` generate `X`, then the weights
  `e (wt c)` generate `X'`. The image of the closure is the closure of the image, and `e` is
  surjective.
- `rootPairingEquiv_indexEquiv_symm_mem_support`: under `hb`, `e⁻¹` maps `b'.support` into
  `b.support`.
- `rootPairingEquiv_mem_support_map`: for every base `b`, the push-forward base `b.map e`
  (Mathlib's `RootPairing.Base.map`) satisfies `hb`. This follows from Mathlib's
  `RootPairing.Base.support_map_eq`.
- `rootPairingEquiv_id_weightEquiv_symm` and `rootPairingEquiv_comp_weightEquiv_symm`: the
  inverse weight isomorphism of `RootPairing.Equiv.id P` is the identity, and that of
  `f.comp e` is `e⁻¹ ∘ f⁻¹`.

### The transports

- `ChevalleyLieData.transport D e hb : ChevalleyLieData P' b'` is defined for
  `D : ChevalleyLieData P b` with the fields listed above. Each field is proved from the field
  of the same name of `D`:
  - `ℓ_pos` uses `e⁻¹ (root i) = root (e⁻¹ i)`;
  - `closure_range_wt` uses `rootPairingEquiv_closure_range_weightEquiv`;
  - `e_zero`, `e_mul`, `e_eq_zero`, `e_one_map_ne_zero`, `φ_natural` and `φ_upper` are the
    fields of `D` at `e⁻¹ j` or `e⁻¹ i`;
  - `e_weight` applies `e` to `wt c = wt d + k • root (e⁻¹ j)`;
  - `φ_lower` and `weyl_conj` rewrite `e⁻¹ (s_i i)` and `e⁻¹ (s_i j)` by the
    reflection-permutation compatibility;
  - `φ_diag` uses the pairing compatibility `⟨e x, i^∨⟩ = ⟨x, (e⁻¹ i)^∨⟩`;
  - `weyl_weight` applies `e` to `wt c = s_{e⁻¹ i} (wt d)` and uses
    `RootPairing.Equiv.weightEquiv_reflection`;
  - `lie_e_e` for `j, j'` is `D.lie_e_e` for `e⁻¹ j, e⁻¹ j'`. The hypothesis
    `root j' ≠ -root j` passes to `e⁻¹ j, e⁻¹ j'` because `e` is additive. A root `k` of `P`
    with `root k = root (e⁻¹ j) + root (e⁻¹ j')` gives the root `e k` of `P'` with
    `root (e k) = root j + root j'`, and the integer `c` is the same.
- `ChevalleyData.transport D e hb : ChevalleyData P' b'` is defined for `D : ChevalleyData P b`
  with the same fields and the same proofs. The commutator relation for the roots `j, j'` of
  `P'` and a linear form `h : X' →+ ℤ` positive on `root j` and `root j'` is `D.commutator` for
  the roots `e⁻¹ j, e⁻¹ j'` and the linear form `h ∘ e`, which is positive on their roots. Its
  list `L` of factors is mapped through `e.indexEquiv` (`(j₀, t) ↦ (e j₀, t)`). The factor roots
  `a • root (e⁻¹ j) + c • root (e⁻¹ j')` go to `a • root j + c • root j'`, and the product of
  the exponentials is unchanged, because `e⁻¹ (e j₀) = j₀`.
- `rfl` simp lemmas for both structures give the fields of the transports:
  - `transport_ℓ_apply`: `(D.transport e hb).ℓ x = D.ℓ (e⁻¹ x)`;
  - `transport_n`: `(D.transport e hb).n = D.n`;
  - `transport_wt`: `(D.transport e hb).wt c = e (D.wt c)`;
  - `transport_e`: `(D.transport e hb).e j k = D.e (e⁻¹ j) k`;
  - `transport_φ`: `(D.transport e hb).φ i R g = D.φ ⟨e⁻¹ i, _⟩ R g`.

### Comparison with `toChevalleyData`

`ChevalleyLieData.toChevalleyData_transport` takes `[Finite J]`; `J'` is then finite by
`Finite.of_equiv J e.indexEquiv`. It proves

`(D.transport e hb).toChevalleyData = D.toChevalleyData.transport e hb`

by `rfl`. The two sides have the same data fields (`ℓ`, `n`, `wt`, `e`, `φ`), and all other
fields are propositions. In particular the commutator relations derived from the transported Lie
relations are those transported from `D.toChevalleyData`, by proof irrelevance.
`toChevalleyData_transport_n`, `_wt`, `_e` and `_φ` state that the two sides have the same `n`,
`wt`, `e` and `φ` field by field. Rewriting with the structure equality inside a field whose
type depends on `n` can fail (the motive is not type correct), and the field lemmas avoid this.

### Identity and composite equivalences

Mathlib's identity equivalence of a root pairing is `RootPairing.Equiv.id P`. Mathlib has no
`RootPairing.Equiv.refl`, and `1 : RootPairing.Equiv P P` is `RootPairing.Equiv.id P` by
definition. Mathlib's composite of `e : RootPairing.Equiv P P'` and
`f : RootPairing.Equiv P' P''` is `f.comp e : RootPairing.Equiv P P''`. The following hold for
both `ChevalleyLieData` and `ChevalleyData`:

- `transport_id` (simp): `D.transport (RootPairing.Equiv.id P) hb = D` for every proof `hb`;
- `transport_id_ℓ_apply`, `transport_id_wt`, `transport_id_e`, `transport_id_φ`: the
  transport along the identity has the same `ℓ`, `wt`, `e` and `φ` as `D` (and the same `n` by
  `transport_n`);
- `transport_comp`: `D.transport (f.comp e) hb'' = (D.transport e hb).transport f hb'` for all
  proofs `hb`, `hb'`, `hb''` of the respective support hypotheses;
- `transport_comp_ℓ_apply`, `transport_comp_wt`, `transport_comp_e`, `transport_comp_φ`: the
  transport along `f.comp e` has the same `ℓ`, `wt`, `e` and `φ` as the iterated transport.

The proofs of the structure equalities destructure `D` and compare the fields. Every data field
except `ℓ` agrees by definition: `(f.comp e).indexEquiv` is `e.indexEquiv.trans f.indexEquiv`,
and the weight map of `f.comp e` is the composite of the weight maps. The fields `ℓ` agree
pointwise by `rootPairingEquiv_id_weightEquiv_symm` and
`rootPairingEquiv_comp_weightEquiv_symm`.

## Origin

The data transported here are the integral Chevalley data of the Library's split existence
construction (modules `ChevalleyData`, `ChevalleyLieData` and `ToChevalleyData` in
`Langlands.GroupScheme.SplitExistence`). They follow R. Steinberg, *Lectures on Chevalley
Groups*, University Lecture Series 66, AMS, 2016, Chapters 1–3 (printed pages 5–32):

- the Chevalley basis and its integral structure constants: Chapter 1, Theorem 1, p. 7;
- the integral form `U_Z` of the enveloping algebra and the admissible lattices `M` with their
  weight decompositions: Chapter 2, Theorem 2, p. 11, and Corollary 1, p. 16;
- the root elements `x_α(t) = exp(t X_α)` acting on `M ⊗ k`, the commutator formula
  (Lemma 15, pp. 19–20) and the elements `w_α(t)` with their action on weights and on root
  elements (Lemma 19, p. 22; Lemma 20, p. 23): Chapter 3, pp. 19–32.

In the structures `ChevalleyLieData` and `ChevalleyData` the based root datum enters only through
the roots `P.root`, the pairing `P.toLinearMap` of weights with coroots, the reflections
`P.reflection` and `P.reflectionPerm`, and the simple indices `b.support`. An equivalence of based
root data preserves all of them:

- roots, by `RootPairing.Hom.root_weightMap_apply`;
- the pairing, by `rootPairingEquiv_toLinearMap_coroot`;
- reflections, by `RootPairing.Equiv.weightEquiv_reflection` and
  `rootPairingEquiv_indexEquiv_reflectionPerm`;
- simple indices, by `hb`.

So the same module `ℤ^n` and the same integer matrices (Steinberg's Chevalley basis acting on an
admissible lattice) serve for an equivalent based root datum after relabelling. This module
states and proves that relabelling for the Library's structures. It is internal to the Library and
is not a numbered result of the source.

One use is a root datum realized on other lattice types, for example the character lattices of a
torus after a change of base field. Chevalley data for one realization then give Chevalley data
for the other with the same structure constants.
