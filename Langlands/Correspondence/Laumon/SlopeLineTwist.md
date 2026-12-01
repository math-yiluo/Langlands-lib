# Slope summands along equivalences, tensor products with lines and families of twists

Module `Langlands.Correspondence.Laumon.SlopeLineTwist`.

This module proves linear algebra for Laumon's slope decomposition of an `ℓ`-adic
representation of the Galois group of a local field (Laumon 1987, (2.1.2.4)–(2.1.2.5), p. 152).
The proof of the conductor formulas (2.3.1.1) in `FourierLocalRankReduction` uses it. The
module contains no hypotheses about sheaves. The last section takes Laumon's Proposition
(2.1.2.7), in the form of `SwanOneTensorStatement` (module `SlopeCalculus`), as an explicit
hypothesis.

## Notation

`K` is a nonarchimedean local field, `Ω` a separable closure, `H` a group and
`f : H →* Gal(Ω/K)`. `E = PadicAlgCl ℓ`. For a finite-dimensional representation `A` of `H` over
`E` (`FiniteRepresentation`), `slopeSummand f A μ` is the slope-`μ` summand `V_μ` and
`ladicSwan f A = Σ_μ μ · dim V_μ` the Swan conductor `s(V)` (module `Slopes`).
`ladicCharacterLine χ` is the line `E` on which `H` acts through `χ : H →* Eˣ`, and
`FiniteRepresentation.twist χ A` is `A` with the action multiplied by `χ`. A
`FiniteRepresentation.Equiv` is an isomorphism of representations.

## Equivalences (`section Equiv`)

- `map_slopeSummand_equiv`: an equivalence `e : A ≃ B` maps `A_μ` onto `B_μ`. The image of
  `A_μ` lies in `B_μ` by `slopeSummand_map_le` (module `SlopesProof`) applied to `e`, and
  the reverse inclusion is the same lemma applied to `e⁻¹`.
- `finrank_slopeSummand_of_equiv`, `ladicSwan_of_equiv`: hence `dim A_μ = dim B_μ` for every `μ`
  and `s(A) = s(B)`.
- `finrank_slopeSummand_inf_of_equiv`: for a subspace `S` of `A`,
  `dim (A_μ ∩ S) = dim (B_μ ∩ e(S))`.

## Tensor product with a line (`section Line`)

Let `L` be a representation with an equivalence `φ : L ≃ ladicCharacterLine χ`.

- `characterLineCoordinate φ : L ≃ₗ E` is the underlying linear equivalence. By
  `characterLineCoordinate_apply_rep` it is `χ`-equivariant.
- `tprodLineEquiv A φ` is the equivalence `A ⊗ L ≃ twist χ A`, `v ⊗ w ↦ φ(w) · v`. Its
  underlying linear map `tprodLineLinearEquiv` is `A ⊗ L ≃ A ⊗ E ≃ A`.
- `map_tprodLineEquiv_range`: `tprodLineEquiv A φ` maps the image of `S ⊗ L` in `A ⊗ L` onto
  `S`, for every subspace `S` of `A`.

Together with the previous section, the slope invariants of `A ⊗ L` are those of `twist χ A`,
and the part `V_1 ⊗ L` of `V ⊗ L` corresponds to `V_1` inside the twist.

## Counting (`section Counting`)

- `card_ne_bot_le_finrank_of_le`: an independent family `(U_a)` of subspaces of a
  finite-dimensional space, all contained in a subspace `P`, has at most `dim P` nonzero
  members. The family restricted to `P` is still independent, and Mathlib's
  `iSupIndep.subtype_ne_bot_le_finrank` bounds its nonzero members.
- `finrank_eq_finsum_of_isInternal`: if `M` is the internal direct sum of `(W_μ)_{μ ∈ ℝ}`, then
  `dim M = Σᶠ_μ dim W_μ`. Only finitely many `W_μ` are nonzero. The proof uses
  `Module.finrank_directSum` over them and identifies the finite sum with the `finsum`.

## Twists of Swan conductor one (`section SwanOneCount`)

`slopeOneSwan f χ A = Σᶠ_μ μ · dim (B_μ ∩ V_1)` with `B = twist χ A`. This is the Swan conductor
`s(V_1 ⊗ L)` of the slope-one part twisted by `χ`, computed from the slopes of `B`. It is the
quantity `s₁` of `SwanOneTensorStatement`.

- `slopeOneSwan_eq_finrank_of_forall_lt_eq_bot`: if `B` decomposes into its slope summands,
  `V_1 ⊆ ⊕_{μ ≤ 1} B_μ` and `B_μ = 0` for `μ < 1`, then `V_1 ⊆ B_1`. Then `B_μ ∩ V_1 = 0` for
  `μ ≠ 1`, so `s(V_1 ⊗ L) = dim V_1`.
- `exists_finset_slopeOneSwan_eq`: let `ι` be a finite additive group and `χ : ι → (H →* Eˣ)` a
  family with `χ (a + b) = χ a · χ b`. Each line `ladicCharacterLine (χ a)` is continuous with a
  finite model, and for `a ≠ 0` it has Swan conductor `1`. Let `V` be a continuous
  representation with a finite model. Assume `SwanOneTensorStatement`, with `f` an embedding
  whose image contains the inertia group and `ℓ` invertible in the residue field. Then there is
  a set `S ⊆ ι` with at most `dim V_1` elements such that `s(V_1 ⊗ L_a) = dim V_1` for every
  `a ≠ 0` outside `S`.

  *Proof.* Write `B^a = twist (χ a) V` and, for `a ≠ 0`, `U_a = ⊕_{μ < 1} B^a_μ`.
  `SwanOneTensorStatement` for `χ a` gives `B^a_μ ⊆ V_1` for `μ < 1`, so `U_a ⊆ V_1`. For
  `b ≠ a`, `B^a` is the twist of `B^b` by `χ (a − b)`, which has Swan conductor `1`
  (`Langlands.twist_twist` and additivity). The same statement applied to `B^b` gives
  `B^b_μ ⊆ B^a_1` for `μ < 1`, so `U_b ⊆ B^a_1`. The summand `B^a_1` meets `U_a` only in `0`,
  because the slope summands of `B^a` are independent (`slopesExact`, module `SlopesProof`).
  Hence the family `(U_a)_{a ≠ 0}` is independent, and by `card_ne_bot_le_finrank_of_le` at
  most `dim V_1` of its members are nonzero. Let `S` be the set of those `a`. For `a ∉ S`,
  `U_a = 0`, so `B^a_μ = 0` for `μ < 1`. `SwanOneTensorStatement` also gives
  `V_1 ⊆ ⊕_{μ ≤ 1} B^a_μ`, and the previous lemma gives `s(V_1 ⊗ L_a) = dim V_1`.

This is the argument behind "pour presque tout `a'`" in Laumon's proof of (2.3.1.1), p. 159.
For distinct parameters `a₁'`, `a₂'` Laumon notes that the parts of slope `< 1` of
`(F_{η_∞})_1 ⊗ Lψ(x a₁')` and `(F_{η_∞})_1 ⊗ Lψ(x a₂')` meet only in `0`, because
`Lψ(x (a₁' − a₂'))` has slope `1` (Exemple (2.1.2.8), p. 154). The lemma makes the count explicit: at
most `dim V_1` parameters are exceptional.

## Dependencies

The module imports `Langlands.Correspondence.Laumon.SlopeSummandTwist`, for the continuity and
finite models of twists by a character line (`isLadicContinuous_twist`,
`isLadicDefinedOverFiniteExtension_twist`), and `Langlands.Correspondence.Laumon.SlopesProof`,
for `slopeSummand_map_le` and `slopesExact`. `FiniteRepresentation.twist` comes from
the module `Langlands.Weil.Representation.Twist`, and `Langlands.twist_twist` from
`Langlands.Representation.Twist.AlgebraProof`.
`SwanOneTensorStatement` comes from the module `SlopeCalculus`. It enters only as a hypothesis
of `exists_finset_slopeOneSwan_eq`. This module does not prove it.

## Source

G. Laumon, *Transformation de Fourier, constantes d'équations fonctionnelles et conjecture de
Weil*, Publ. Math. IHÉS 65 (1987), 131–210: (2.1.2.4)–(2.1.2.5), p. 152; Proposition (2.1.2.7),
p. 153; Exemple (2.1.2.8), p. 154; proof of Proposition (2.3.1.1), p. 159.
