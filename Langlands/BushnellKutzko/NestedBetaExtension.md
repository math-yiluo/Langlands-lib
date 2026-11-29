# Transporting an extension along nested orders

Module: `Langlands.BushnellKutzko.NestedBetaExtension`.

Source: C. J. Bushnell and P. C. Kutzko, *The admissible dual of GL(N) via compact open
subgroups* (1993), Proposition (5.2.5), printed p. 169 (PDF p. 181): existence of `κ` with
property (i) and the induction equivalence (iii) over `U(𝔅) U¹(𝔄)`; notation (5.1.12)–(5.1.16).

## Statements

- `Intertwines.of_comp_inclusion_right`. Let `K₂' ≤ K₂`. If `x` intertwines `ρ₁` with the
  restriction of `ρ₂` to `K₂'`, and every `g ∈ K₂` with `x g x⁻¹ ∈ K₁` lies in `K₂'`, then `x`
  intertwines `ρ₁` with `ρ₂`.
- `exists_intertwiningMap_toAmbient_of_intertwines_one`. Let `M ≤ Γ` be subgroups of `G`, `τ` a
  representation of `M`, and `π` a representation of `Γ`. If the identity intertwines `τ` with
  `π`, then there is a nonzero map of representations of `M ∩ Γ ≤ Γ` from `τ` to the restriction
  of `π`.
- `heisenberg_equiv_of_summand`. Let `π` be a finite-dimensional representation of a subgroup
  `Γ ≥ J¹(β, 𝔄)`, trivial on `U^k(𝔄') ∩ Γ` for some lattice chain `𝔄'` and some `k`. Let `S` be
  an irreducible subrepresentation of `π` restricted to `J¹`, and suppose the simple character
  `θ` maps nontrivially into `S` restricted to `H¹`. If every Heisenberg representation over
  `θ` on a space in the universe of `π` is equivalent to `η`, then `S ≅ η`.
- `exists_nested_extension_inducing` (BK93 (5.2.5), existence). Let `[𝔄₁, n₁, 0, β]` and
  `[𝔄₂, n₂, 0, β]` be simple strata with the same element `β`, every lattice of the chain of `𝔄₁`
  being a lattice of the chain of `𝔄₂`. Let `θ₁`, `θ₂` be simple characters agreeing on
  `H¹₁ ∩ H¹₂`, and let `η₁`, `η₂` be finite-dimensional representations of `J¹₁`, `J¹₂`. The
  hypotheses on them are the facts of BK93 (5.1.1) and (5.1.8) used in the proof:
  - `η₁` is irreducible;
  - uniqueness of the Heisenberg representations over `θ₁` and `θ₂`, in the universes needed;
  - `ηᵢ` restricted to `H¹ᵢ` is the scalar `θᵢ`, and `(dim ηᵢ)² = (J¹ᵢ : H¹ᵢ)`;
  - `I_G(ηᵢ) = J¹ᵢ B^× J¹ᵢ`;
  - the `y`-intertwining space of `η₁` is a line for `y ∈ B^×`.

  Let `κ₁` be a finite-dimensional representation of `J₁ = J(β, 𝔄₁)` with `κ₁|J¹₁ ≅ η₁` and
  intertwined by every element of `B^×`. Then there is a representation `κ₂` of `J₂` on the
  space of `η₂` with `κ₂|J¹₂ = η₂` such that, in `Γ = U(𝔅₂) U¹(𝔄₂)`,
  `Ind_{U(𝔅₂) J¹₁}^Γ (κ₁|U(𝔅₂) J¹₁) ≅ Ind_{J₂}^Γ κ₂`.
  Here `U(𝔅₂) J¹₁ ≤ J₁` because `U(𝔅₂) ≤ U(𝔅₁)`.

## Relation to the source

BK93 (5.2.5) takes `𝔅₁ = 𝔅_M` maximal and `κ₁ = κ_M` from (5.2.4). Here `𝔅₁` is arbitrary
(nested as above) and `κ₁` is any extension of `η₁` intertwined by `B^×`. The conclusion is
(5.2.5)(i) together with the equivalence (5.2.5)(iii) of the representations induced to
`U(𝔅₂) U¹(𝔄₂)`. Part (ii) (irreducible induction to `U(𝔄₂)`) and the uniqueness of `κ` are not
proved here.

## Proof

1. By the (5.1.14) step (`exists_heisenberg_extension_of_inducing`), `η₁` extends to `η̂` on
   `Q = U¹(𝔅₂) J¹₁`, and `Ind_Q^{U¹(𝔄₂)} η̂ ≅ Ind_{J¹₂}^{U¹(𝔄₂)} η₂`. By (5.1.19)
   (`centralizer_intertwines_heisenberg_extension`), `B^×` intertwines `η̂`.
2. By the uniqueness form of (5.1.18) (`equiv_of_centralizer_intertwined_extensions`),
   `κ₁|Q ≅ η̂`.
3. `θ₂` occurs in `η₂`, so by Mackey theory it occurs in `Ind_{J¹₂}^{U¹(𝔄₂)} η₂ ≅ Ind_Q η̂`.
   Mackey theory again gives `u ∈ U¹(𝔄₂)` intertwining `θ₂` with `η̂ ≅ κ₁|Q`.
4. For `g ∈ U(𝔅₂) J¹₁` with `u g u⁻¹ ∈ H¹₂`, `g` lies in `U¹(𝔄₂)` and hence in `Q`. This uses
   the product decomposition `U(𝔅₂) J¹₁ = U(𝔅₂) · J¹₁`, which holds since `U(𝔅₂)` normalizes
   `J¹₁`. So `u` intertwines `θ₂` with `κ₁|U(𝔅₂) J¹₁`.
5. By Mackey theory, `θ₂` occurs in the restriction to `H¹₂` of
   `Ind_{U(𝔅₂) J¹₁}^Γ (κ₁|U(𝔅₂) J¹₁)`.
6. The inducing comparison (`exists_extension_of_inducing_comparison_of_map`) is applied in `Γ`
   with `H = J¹₂`, `A = J₂`, `L = H¹₂`. Its inputs are:
   - semisimplicity, since the induced representation is trivial on a deep normal unit group
     `U^m(𝔄₂)`;
   - identification of summands over `θ₂` with `η₂` (`heisenberg_equiv_of_summand`);
   - containment of the self-intertwining of `η₂` in `J₂`, because
     `B^× ∩ Γ ≤ B^× ∩ U(𝔄₂) = U(𝔅₂)`;
   - the degree identity `relIndex_nestedInduction_mul_dimension_eq`.

   It gives `κ₂`, which is moved from the subgroup of `Γ` back to `J₂`.
