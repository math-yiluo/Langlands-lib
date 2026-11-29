# Proof of the degree identity for nested orders

Module: `Langlands.BushnellKutzko.NestedHeisenbergDegreeProof`.

`nestedHeisenbergDegree` proves `NestedHeisenbergDegreeStatement`: for simple strata
`[𝔄₁, n₁, 0, β]` and `[𝔄₂, n₂, 0, β]` whose lattice chains are nested (every lattice of the
chain of `𝔄₁` is one of the chain of `𝔄₂`), simple characters `θᵢ ∈ C(𝔄ᵢ, 0, β)` and
representations `ηᵢ` of `J¹(β, 𝔄ᵢ)` lying over `θᵢ`,

`dim η₁ · (U¹(𝔄₂) : U¹(𝔅₂) J¹(β, 𝔄₁)) = dim η₂ · (U¹(𝔄₂) : J¹(β, 𝔄₂))`.

Source: C. J. Bushnell and P. C. Kutzko, *The admissible dual of GL(N) via compact open
subgroups*, Annals of Mathematics Studies 129 (1993): Proposition (5.1.2) and Lemma (5.1.5),
printed pp. 158–160 (PDF pp. 170–172), and equation (5.1.17), printed p. 163 (PDF p. 175). The
registered source `bushnell-kutzko-1993-admissible-dual-gln` has SHA-256
`811693b94c03fcbc2cfe33955bc5a00b0fc0b5645ca343f8cc1a3c6511de9c73`.

## Notation

`A = End_F(V)`, `B` is the centralizer of `β`, `a_β = [β, -]`, and `𝔓ᵢ` is the radical of `𝔄ᵢ`.
The level-one lattices are `𝔥¹ᵢ` and `𝔍¹ᵢ` (`simpleHLayer`, `simpleJLayer`), with
`H¹(β, 𝔄ᵢ) = 1 + 𝔥¹ᵢ` and `J¹(β, 𝔄ᵢ) = 1 + 𝔍¹ᵢ`, and `𝔔ᵢ = 𝔓ᵢ ∩ B` (`centralizerLattice`). The
dual `X*` of a lattice `X` is `traceLatticeDual X`, the `y` with `tr(X y) ⊆ 𝔭_F`. For lattices
`D ⊆ X`, `(X : D)` is the index of additive groups.

## Route

BK93 prove (5.1.2) with Haar measures on `A` and on `B`, the exact sequence (3.1.16) built from
`a_β` and a tame corestriction, and the duality (5.1.5). The Lean proof replaces measures by
indices over one small lattice and uses no tame corestriction. It has four parts.

**Group indices as lattice indices.** `relIndex_eq_of_sub_one_mem` says: if `K` and `K'` are
groups of units described by `g ∈ K ↔ g - 1 ∈ X` and `g ∈ K' ↔ g - 1 ∈ D`, every element of `X` is
`g - 1` for a unit `g`, and `K` preserves `D` under left multiplication, then
`(K : K ∩ K') = (X : X ∩ D)`; the map is `g ↦ g - 1`. `LatticeChain.unitFiltration_relIndex_eq`
applies this with `K' = U^N(𝔄)` and `D = 𝔓^N` for `N ≥ 1` and any lattice `X ⊆ 𝔓`.

**Trace duality.** `relIndex_le_of_trace_pairing` bounds `(P : P₀)` by `(Q : Q₀)` when
`(x, y) ↦ ψ_F(tr(x y))` pairs `P/P₀` with `Q/Q₀` with trivial left kernel; it uses the Library's
`quotientCharacterPairing` and `index_le_of_quotientCharacterPairing`. Applied in both
directions, it gives `relIndex_traceLatticeDual`, the index identity `(Y : X) = (X* : Y*)` of
BK93 (5.1.5).

**The lattice identity.** Let `D` be a lattice with `D ⊆ 𝔥¹₁ ∩ 𝔥¹₂`, `a_β(D) ⊆ 𝔄₂` and
`(𝔓₂ : D)` finite.

- `simpleLayer_relIndex_mul`: for one simple stratum,
  `(𝔓 : D) · (𝔄 ∩ a_β(A) : a_β(D)) · (𝔔 : D ∩ 𝔔) = (𝔍¹ : D) · (𝔥¹ : D)`. It comes from
  `relIndex_mul_of_traceLatticeDual` and the Library theorem `simpleLayer_traceDual_adjoint`,
  which gives `𝔥¹* = a_β(𝔍¹) + 𝔄` (the identity BK93 cite as (3.1.19)) and
  `(𝔥¹)* ∩ a_β(A) = a_β(𝔍¹)`. The kernel of `a_β` on `𝔍¹` is `𝔔`, and `𝔓* = 𝔄`.
- `traceLatticeDual_order_inf_range`: `(𝔄 ∩ a_β(A))* = 𝔓 + ker a_β`, given an `F`-linear
  projection `p` of `A` onto `B` that preserves `𝔓`. The inclusion `⊆` writes `x = (x - p x) + p x`
  and uses the trace adjoint of `p`. The Library theorem `exists_common_centralizer_projection`
  supplies `p` for `𝔄₁`.
- `refinement_endFiltration_one_relIndex`: for nested chains,
  `(𝔓₂ : 𝔓₁) = (𝔄₁ ∩ a_β(A) : 𝔄₂ ∩ a_β(A)) · (𝔔₂ : 𝔔₁)`. Write `X = 𝔄₂ + (𝔄₁ ∩ a_β(A))`.
  (5.1.5) for `𝔓₁ ⊆ 𝔓₂` gives `(𝔓₂ : 𝔓₁) = (𝔄₁ : 𝔄₂)`. (5.1.5) for `X ⊆ 𝔄₁` gives
  `(𝔄₁ : X) = (X* : 𝔓₁)`, and `X* = 𝔓₂ ∩ (𝔓₁ + ker a_β) = 𝔓₁ + 𝔔₂` by the previous item, so
  this index is `(𝔔₂ : 𝔔₁)`. Multiplicativity of indices along `𝔄₂ ⊆ X ⊆ 𝔄₁` gives the
  remaining factor `(X : 𝔄₂) = (𝔄₁ ∩ a_β(A) : 𝔄₂ ∩ a_β(A))`.
- `nested_simpleLayer_relIndex` combines the two instances of the first item with the third:
  `(𝔥¹₂ : D) · (𝔍¹₂ : D) · (𝔔₁ : D ∩ 𝔔₁)² = (𝔥¹₁ : D) · (𝔍¹₁ : D) · (𝔔₂ : D ∩ 𝔔₂)²`.

**The main theorem.** `nestedHeisenbergDegree` proceeds as follows.

1. The Library theorem `heisenbergRepresentation_of`, with `simpleCharacterPairing`,
   `simpleCharacterIntertwining` and `simpleStratumGroupProperties`, gives
   `(dim ηᵢ)² = (J¹(β, 𝔄ᵢ) : H¹(β, 𝔄ᵢ))` (BK93 (5.1.1)).
2. `exists_unitFiltration_le_simpleHGroup_one` gives `kᵢ` with `U^{kᵢ}(𝔄ᵢ) ⊆ H¹(β, 𝔄ᵢ)`. With
   `e₂` the period of the chain of `𝔄₂`, put `N = e₂ k₁ + k₂ + n₂`. Since
   `U^{e₂ k₁}(𝔄₂) ⊆ U^{k₁}(𝔄₁)`, the group `U^N(𝔄₂)` lies in both `H¹` groups. Then `D = 𝔓₂^N`
   lies in `𝔥¹₁ ∩ 𝔥¹₂`, and `a_β(D) ⊆ 𝔄₂` because `β ∈ 𝔓₂^{-n₂}`.
3. `LatticeChain.unitFiltration_relIndex_eq` turns the indices over `U^N(𝔄₂)` of `H¹(β, 𝔄ᵢ)`,
   `J¹(β, 𝔄ᵢ)`, `U¹(𝔄₂)`, `U¹(𝔅₂) = 1 + 𝔔₂` and `J¹(β, 𝔄₁) ∩ U¹(𝔅₂) = 1 + 𝔔₁` into the
   lattice indices over `D` of `𝔥¹ᵢ`, `𝔍¹ᵢ`, `𝔓₂`, `𝔔₂` and `𝔔₁`.
4. The product decomposition `exists_mul_of_mem_sup_simpleJGroup` and
   `index_subgroupOf_eq_of_forall_mul` give
   `(U¹(𝔅₂) J¹(β, 𝔄₁) : J¹(β, 𝔄₁)) = (U¹(𝔅₂) : J¹(β, 𝔄₁) ∩ U¹(𝔅₂))`, hence
   `(𝔔₁ : D ∩ 𝔔₁) · (U¹(𝔅₂) J¹(β, 𝔄₁) : J¹(β, 𝔄₁)) = (𝔔₂ : D ∩ 𝔔₂)`.
5. Multiplicativity of indices along `U^N(𝔄₂) ⊆ H¹ ⊆ J¹ ⊆ U¹(𝔄₂)` and
   `U^N(𝔄₂) ⊆ J¹(β, 𝔄₁) ⊆ U¹(𝔅₂) J¹(β, 𝔄₁) ⊆ U¹(𝔄₂)` gives four further relations. With
   `nested_simpleLayer_relIndex`, the private lemma `degree_arith` shows that both sides of the
   conclusion have the same square times a nonzero natural number, so they are equal.
