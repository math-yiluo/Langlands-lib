# Extensions of a Heisenberg representation intertwined by the centralizer

Module: `Langlands.BushnellKutzko.CentralizerStableExtensions`.

Source: C. J. Bushnell and P. C. Kutzko, *The admissible dual of GL(N) via compact open
subgroups* (1993), Proposition (5.1.18), printed p. 164 (PDF p. 176), and the surrounding
notation (5.1.12)–(5.1.16).

## Statements

- `relativeEndUnits_unitFiltration_one_le_of_conj_stable`. Let `E/F` be a finite extension acting
  on `V`, and let `L₁`, `L₂` be `𝔬_F`-lattice chains normalized by `E^×` such that every lattice
  of `L₁` is a lattice of `L₂`. Write `B^×` for the image of `Aut_E(V)` in `G = Aut_F(V)`. Let
  `N ≤ G` be a subgroup containing `B^× ∩ U¹(𝔄₁)`. Suppose that whenever `y ∈ B^×` and
  `x ∈ B^× ∩ U¹(𝔄₂)` satisfy `y⁻¹ x y ∈ U¹(𝔄₂) ∩ N`, also `x ∈ N`. Then
  `B^× ∩ U¹(𝔄₂) ≤ N`.
- `subfieldUnits_mem_stabilizer_of_eq`: normalization of a chain by `F[b]^×` transports along an
  equality `b = β`.
- `twist_eq_self_of_forall_eq_one`: twisting by the trivial character changes nothing.
- `equiv_of_centralizer_intertwined_extensions`. Let `[𝔄₁, n₁, 0, β]` and `[𝔄₂, n₂, 0, β]` be
  simple strata with the same `β`, every lattice of the chain of `𝔄₁` being a lattice of the
  chain of `𝔄₂`. Let `ρ₁`, `ρ₂` be complex representations of `U¹(𝔅₂) J¹(β, 𝔄₁)`, with `ρ₁`
  finite-dimensional. Assume:
  - their restrictions to `J¹(β, 𝔄₁)` are equivalent, and that of `ρ₁` is irreducible;
  - every `y ∈ B^×` intertwines `ρ₁` with itself and `ρ₂` with itself;
  - for `y ∈ B^×`, the space of `y`-intertwiners of `ρ₁` restricted to `J¹(β, 𝔄₁)` is
    one-dimensional.

  Then `ρ₁ ≅ ρ₂`.

## Relation to the source

BK93 (5.1.18) asserts that the representation `η̂` of `U¹(𝔅₂) J¹₁` constructed in (5.1.14)
restricts compatibly when the orders vary. Its proof compares induced representations. The
uniqueness statement here contains what that comparison is used for: any two extensions of the
Heisenberg representation `η₁` to `U¹(𝔅₂) J¹₁` that are intertwined by `B^×` are equivalent.
It applies, for example, to the restriction of a `β`-extension and to the representation of
(5.1.14). The hypotheses on `η₁` (irreducibility, one-dimensional intertwining on `B^×`) are the
Heisenberg facts of BK93 (5.1.1) and (5.1.8); here they are hypotheses. The argument, as
implemented, is internal to this development and not the printed one.

## Proof

`J¹₁` is normal in `Q = U¹(𝔅₂) J¹₁`: by the published group properties (BK93 (3.1.15)),
`U(𝔅₂) ≤ U(𝔅₁)` normalizes it. Hence `ρ₂ ≅ ρ₁ ⊗ χ` for a character `χ` of `Q` trivial on
`J¹₁`. Since `B^×` intertwines `ρ₁` and `ρ₁ ⊗ χ` and the intertwining spaces on `J¹₁` are lines,
`χ` is intertwined by every element of `B^×`.

Apply the stability statement to the kernel of `χ`, viewed in `G`. It contains
`U¹(𝔅₁) ≤ J¹₁`, and conjugation stability is the intertwining property of `χ`. Hence `χ` is
trivial on `U¹(𝔅₂)`, so on `Q`, and `ρ₁ ≅ ρ₂`.

The stability statement is reduced to the general lattice-chain statement
`LatticeChain.unitFiltration_one_le_of_conj_stable` of `RefinedUnitStability`. The reduction
passes to the `𝔬_E`-lattice chains with the same lattices, using the published identification
of the relative unit filtrations (`mem_unitFiltration_restrictScalars_iff`).
