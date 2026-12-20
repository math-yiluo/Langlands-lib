# Real Levi traces: independence and the local intertwining expansion

The module `Langlands.Endoscopy.Tempered.RealLeviTraces` (namespace of the same
name) supplies the two archimedean inputs of the weak intertwining comparison
in Arthur's §6.4 and Mok's §7.4, at one real place:

1. linear independence of the Levi traces
   `f ↦ ∑_{π ↦ π_M} ⟨x₀, π⟩ f_G(π)` on the allowed archimedean tests, including
   the restriction to tests invariant under the outer automorphism in the even
   orthogonal case;
2. the expansion of the normalized intertwining trace `f_G(φ, x)` at every
   component `x = x₀ x_M` of `S_{φ,ell}` in terms of these Levi traces, the
   signs `ε(π_M)` and the Levi labels.

Both are proved from explicit algebraic hypotheses on modules over a test
algebra. The analytic and classification inputs (Shelstad's packets and
pairings, admissibility, irreducibility, the real local relation on
constituents) enter as named fields of a hypothesis structure and are listed
under "Retained hypotheses" below. The module imports
`Langlands.LinearAlgebra.FiniteSimpleTrace`,
`Langlands.Endoscopy.Tempered.WeakPacket`,
`Langlands.Endoscopy.Packet.CoTempered` and `Mathlib.RingTheory.Idempotents`.

## Sources

- J. Arthur, *The Endoscopic Classification of Representations: Orthogonal and
  Symplectic Groups*, AMS Colloquium Publications 61, 2013
  (`arthur-2013-endoscopic-classification`), §6.4, printed pp. 334–336. On
  p. 335: for `F = ℝ` the group `S_{φ_M}` acts simply transitively on
  `S_{φ,ell}` by translation; Shelstad's results give the packets `Π̃_φ`,
  `Π̃_{φ_M}`, a surjection `π ↦ π_M` and a pairing with
  (6.4.7) `f'_G(φ, x) = ∑_π ⟨x, π⟩ f_G(π)` for `x ∈ S_φ` and
  (6.4.8) `f_G(φ, x) = ∑_π ε(π_M) ⟨x, π⟩ f_G(π)` for `x ∈ S_{φ,ell}`, where
  `ε(π_M) = ε_{π_M}(x) = ±1` depends only on `π_M`. Lemma 6.4.2 and
  (6.4.9)–(6.4.11) (p. 336) then run a Fourier argument over the torsor
  `S_{φ,ell}`; that argument is not part of this module.
- C. P. Mok, *Endoscopic classification of representations of quasi-split
  unitary groups*, arXiv:1206.0882v5 (`mok-1206-0882-v5`): Proposition 7.1.2,
  display (7.1.5), printed p. 191 (the same relation with characters
  `ε_{π_M}` of `S_φ` pulled back from `R_φ`); Lemma 7.4.4 and Proposition
  7.4.5, printed p. 205, which refer to Arthur's Lemma 6.4.2 for the Fourier
  argument.
- The finite-dimensional independence of traces of pairwise inequivalent
  simple modules is the Library theorem
  `Langlands.FiniteSimpleTrace.eq_zero_of_sum_trace_eq_zero`, proved there by
  Jacobson density.
- The passage from a simple module `W` over `A` to the simple module `e W`
  over the corner ring `e A e` is the standard idempotent-corner
  correspondence, often attributed to J. A. Green (*Polynomial Representations
  of GL_n*, Lecture Notes in Mathematics 830, 1980, §6.2). That text was not
  consulted; the Lean proofs below are self-contained.

## Model

The archimedean test space is modelled by a complex algebra `A` (`Ring A`,
`Algebra ℂ A`); in the application `A` is the convolution algebra of `K`-finite
test functions on `G(ℝ)` with a unit adjoined. A representation enters through
its Harish-Chandra module, an `A`-module `W` that is also a complex vector space
with `IsScalarTower ℂ A W`. The chosen finite set of `K`-types enters through an
idempotent `e : A` (the sum of the corresponding `K`-type projectors). The
finite piece `e • W` is `piece e W`, the range of `w ↦ e • w`. For a test `f`
with `e f e = f`, the operator `π(f)` kills `(1 - e) W` and maps into `e • W`,
so its trace is the trace on the finite piece; `pieceTrace e W x` is the trace
of `w ↦ (e x e) • w` on `piece e W`.

In the even orthogonal case Arthur works with the algebra `H̃(G)` of tests
invariant under the outer automorphism, and the elements of `Π̃_φ` are outer
orbits `{π, π^θ}`. Here an algebra automorphism `θ : A →ₐ[ℂ] A` with
`θ e = e` and `θ ∘ θ = id` models the outer automorphism, and the allowed tests
are `invariantTests e θ = {x | e x e = x ∧ θ x = x}`. Outside the even
orthogonal case one takes `θ = id`.

## General algebra

- Corner ring. For an idempotent `e` (`he : IsIdempotentElem e`) the module
  uses Mathlib's corner ring `he.Corner` and equips it with complex scalars:
  `cornerModule he` and `cornerAlgebra he` (unit `e`). Helper lemmas:
  `mem_corner`, `corner_eq`, `cornerVal`, `cornerVal_injective`,
  `corner_one_val`, `corner_mul_val`, `corner_add_val`.
- Finite pieces. `piece e W`, `mem_piece` (`w ∈ piece e W ↔ e • w = w`),
  `smul_mem_piece`, the corner action `pieceModule he` with
  `pieceModule_smul_val` and `pieceModule_isScalarTower`, and
  `cornerOf he x = e x e` with `cornerOf_smul`.
- `piece_isSimpleModule`: if `W` is a simple `A`-module and `piece e W ≠ ⊥`,
  then `piece e W` is a simple module over the corner ring. Proof: for
  `u ≠ 0` and `w` in the piece, simplicity of `W` gives `y` with `y • u = w`;
  then `(e y e) • u = e • y • u = e • w = w`.
- `nonempty_equiv_of_piece`: if `W`, `W'` are simple with nonzero pieces and
  the pieces are isomorphic over the corner ring, then `W ≃ₗ[A] W'`. Proof:
  let `φ` be the isomorphism and `u ≠ 0` in the piece of `W`. If `y • u = 0`
  but `y • φ u ≠ 0`, simplicity of `W'` gives `z` with `z y • φ u` equal to a
  nonzero vector `p` of the piece of `W'`; then `e (z y) e` kills `u`, hence
  kills `φ u`, while it sends `φ u` to `e • p = p`, a contradiction. So the
  annihilator of `u` is contained in that of `φ u`, and `a • u ↦ a • φ u` is a
  well-defined nonzero `A`-linear map `W → W'` (`Submodule.liftQ` through
  `A ⧸ ann u ≃ W`), bijective by Schur's lemma
  (`LinearMap.bijective_or_eq_zero`).
- Traces. `pieceOp e W x` is `w ↦ (e x e) • w` on the piece and
  `pieceTrace e W x` its trace; `pieceOp_apply`, `pieceOp_add`,
  `pieceTrace_add`, `pieceOp_compress`, `pieceTrace_compress`
  (`x` and `e x e` have the same piece trace), `toLinearMap_corner` (a corner
  element acts on the piece by its compressed operator).
- `eq_zero_of_sum_pieceTrace` (independence on a common finite piece): let
  `W i` (`i` in a finite type) be simple `A`-modules whose pieces are
  finite-dimensional and nonzero, pairwise non-isomorphic over `A`. If
  `∑ i, c i * pieceTrace e (W i) x = 0` for every `x : A`, then every
  `c i = 0`. Proof: by `piece_isSimpleModule` the pieces are simple
  finite-dimensional modules over the corner ring; by
  `nonempty_equiv_of_piece` they are pairwise non-isomorphic there; by
  `toLinearMap_corner` the relation holds for every corner element; then
  `Langlands.FiniteSimpleTrace.eq_zero_of_sum_trace_eq_zero` applies. The
  density statement on the finite pieces, that the corner ring maps onto the
  product of the endomorphism algebras of the pieces in the needed form, is
  proved in that Library module, not assumed.
- Outer twists. `pieceTwist` restricts a `θ`-semilinear isomorphism
  `τ : W₁ ≃ₗ[ℂ] W₂` (`τ (x • w) = θ x • τ w`) to the pieces when `θ e = e`, and
  `pieceTrace_twist` gives `pieceTrace e W₁ x = pieceTrace e W₂ (θ x)`
  (conjugation invariance of the trace, `LinearMap.trace_conj'`).
- `invariantTests e θ` (a complex subspace of `A`) and
  `average_mem_invariantTests`: for `θ e = e`, `θ ∘ θ = id`, the average
  `e x e + θ (e x e)` is an allowed test.
- `eq_zero_of_sum_orbitTrace` (independence on invariant tests, outer orbits
  and stabilizers): data `σ : R → R` and `θ`-semilinear isomorphisms
  `τ r : W (σ r) ≃ₗ[ℂ] W r`, orbit map `orbit : R → O` with
  `orbit (σ r) = orbit r`, and representatives `rep` with
  `orbit (rep o) = o`; the `W r` are simple with finite-dimensional nonzero
  pieces and pairwise non-isomorphic. If
  `∑ o, c o * pieceTrace e (W (rep o)) t = 0` for all `t` in
  `invariantTests e θ`, then every `c o = 0`. Proof: apply the relation to
  `t = e x e + θ (e x e)` for arbitrary `x`; by `pieceTrace_twist` this gives
  `∑ o, c o * (tr_{W (rep o)} x + tr_{W (σ (rep o))} x) = 0` for every `x`.
  Regroup by representations and apply `eq_zero_of_sum_pieceTrace`. The
  coefficient of `W (rep o)` is `2 c o` if the orbit is fixed
  (`σ (rep o) = rep o`, stabilizer of order two) and `c o` if it is free, since
  `σ (rep o')` lies in the orbit `o'`. Both are nonzero unless `c o = 0`.
- Induced modules. `trace_pi_diag`: the trace of a block-diagonal operator on
  a finite product of finite-dimensional spaces is the sum of the block
  traces. `operatorOp e I R x` is `w ↦ (e x e) • R w` on the piece of `I`, for an
  `A`-linear `R : I →ₗ[A] I`; its trace `operatorTrace e I R x` is
  `tr (R ∘ I(x))` on the piece. `decPiece` restricts an `A`-linear
  decomposition `I ≃ₗ[A] ∀ c, U c` to the pieces, and `operatorTrace_eq`
  shows: if `R` acts on each component `U c` by the scalar `κ c`, then
  `operatorTrace e I R x = ∑ c, κ c * pieceTrace e (U c) x`.
- `sum_comp_eq_sum_card` regroups a finite sum along the fibres of a map.

## Real-place data

`RealLeviData P X`, for a real packet `P : Signs.RealPacket G` of the Library
module `Langlands.Endoscopy.Tempered.WeakPacket` and a type `X` of components,
has the fields:

- `Alg`, with ring and complex algebra instances: the test algebra;
- `e : Alg`: the projector to the chosen finite set of `K`-types;
- `θ : Alg →ₐ[ℂ] Alg`: the outer automorphism on tests;
- `Rep` (finite) and `W : Rep → Type`: the irreducible representations of
  `G(ℝ)` that occur, with their Harish-Chandra modules;
- `σ : Rep → Rep` and `twist q : W (σ q) ≃ₗ[ℂ] W q`: the outer twist
  `π ↦ π^θ`;
- `Orb` (finite), `orbit : Rep → Orb` and `rep : Orb → Rep`: the outer orbits,
  which are the elements `π` of `Π̃_φ`, with a representative of each;
- `lev : Orb → P.members`: the map `π ↦ π_M` to the Levi packet;
- `Ind`: the induced module `⨁_{π_M} I_P(π_M)`, with `Con` (finite),
  `con : Con → Rep` and `dec : Ind ≃ₗ[Alg] ∀ c, W (con c)`: its irreducible
  constituents and its decomposition;
- `op : X → (Ind →ₗ[Alg] Ind)`: the normalized intertwining operator
  `R_P(w_x, π̃_M, φ)` at the component `x = x_b` indexed by `b : X`;
- `pairing : X → Orb → ℂ` and `base : Orb → ℂ`: the pairings `⟨x_b, π⟩` and
  `⟨x₀, π⟩`;
- `sign : P.members → ℂ`: the signs `ε(π_M)`.

`RealLeviData.Hypotheses D emb`, for `emb : X → G.S` (the component `b`
contributes `x_b = x₀ x_M` with `x_M` the image of `P.restrict (emb b)`), is the
conjunction of:

- `idempotent : IsIdempotentElem D.e`, `θ_e : D.θ D.e = D.e`,
  `θ_invol : ∀ t, D.θ (D.θ t) = t`;
- `twist_smul`: `twist q (t • w) = θ t • twist q w`;
- `orbit_σ`, `orbit_rep`, and `fibre` (each orbit is `{rep o, σ (rep o)}`);
- `simple : ∀ q, IsSimpleModule D.Alg (D.W q)`;
- `finite : ∀ q, FiniteDimensional ℂ (piece D.e (D.W q))`;
- `nonzero : ∀ q, piece D.e (D.W q) ≠ ⊥`;
- `inequivalent : Pairwise fun q q' => ¬ Nonempty (D.W q ≃ₗ[D.Alg] D.W q')`;
- `occurs`: every Levi member is `π_M` for some constituent `π`;
- `base_sign`: `⟨x₀, π⟩ = ± 1`; `sign_sign`: `ε(π_M) = ± 1`;
- `local_relation`: `dec (op b w) c = (ε(π_M) ⟨x_b, π⟩) • dec w c`, where
  `π` is the orbit of `con c`;
- `torsor`: `⟨x_b, π⟩ = ⟨x₀, π⟩ · parityCharacter (P.label π_M (P.restrict (emb b)))`.

Definitions:

- `Tests = invariantTests D.e D.θ`, the allowed tests;
- `orbitTrace o t = pieceTrace D.e (D.W (D.rep o)) t`, the character
  `f_G(π)` of the orbit `π = o`;
- `trace m t = ∑_{c, π_M = m} ⟨x₀, π⟩ · pieceTrace D.e (D.W (con c)) t`, the
  trace of `R_P(w_{x₀}) ∘ I_P(π_M, f)` with the sign `ε(π_M)` removed;
- `expansion b t = operatorTrace D.e D.Ind (D.op b) t`, the trace
  `tr (R_P(w_{x_b}) ∘ I_P(f))`, which is `f_G(φ, x_b)`;
- `scalar m = sign m`.

Theorems, all under `H : D.Hypotheses emb`:

- `scalar_ne_zero H m : D.scalar m ≠ 0`.
- `expansion_eq H b t`:
  `D.expansion b t = ∑ m, D.scalar m * Packet.parityCharacter (P.label m (P.restrict (emb b))) * D.trace m t`.
  This is (6.4.8) at `x = x₀ x_M`, written through the Levi traces. Proof:
  `operatorTrace_eq` with `κ c = ε(π_M) ⟨x_b, π⟩` (from `local_relation`),
  then `torsor`, then regrouping the constituents by `π_M`
  (`Finset.sum_fiberwise`).
- `pieceTrace_eq_orbitTrace H q t ht`: on an allowed test `t`, every
  representation in an orbit has the orbit's trace (by `fibre` and
  `pieceTrace_twist`, since `θ t = t`).
- `linearIndependent_trace H`:
  `LinearIndependent ℂ (fun m (t : D.Tests) => D.trace m t)`. Proof: a relation
  `∑ m, g m * D.trace m t = 0` on allowed tests becomes, by
  `pieceTrace_eq_orbitTrace` and regrouping, the orbit relation
  `∑ o, n o * g (lev o) * ⟨x₀, o⟩ * orbitTrace o t = 0` with `n o` the number
  of constituents in the orbit `o`. By `eq_zero_of_sum_orbitTrace` every
  coefficient vanishes. For a member `m`, `occurs` gives a constituent above
  `m`, whose orbit has `n o ≥ 1` and `⟨x₀, o⟩ = ±1`; hence `g m = 0`.

## Retained hypotheses and what they leave open

The fields of `Hypotheses` are inputs, not proved here. Their sources:

- Harish-Chandra theory: `simple` (the Harish-Chandra module of an irreducible
  admissible representation is a simple module over the `K`-finite test
  algebra), `finite` (admissibility: each `K`-type has finite multiplicity, so
  the piece for a finite set of `K`-types is finite-dimensional) and
  `inequivalent` (distinct indices are infinitesimally inequivalent). The
  module does not construct the test algebra or prove these facts.
- The choice of `K`-types: `nonzero` holds once the finite set contains one
  `K`-type of each of the finitely many representations; `θ_e` holds once the
  set is stable under the outer automorphism. `idempotent` and `θ_invol` are
  properties of the projector and of the outer automorphism.
- Outer orbits: `twist_smul`, `orbit_σ`, `orbit_rep`, `fibre` record that
  `π^θ` is `π` composed with `θ` and that the elements of `Π̃_φ` are the orbits
  `{π, π^θ}`, free or fixed.
- Shelstad's theory for real groups (Arthur §6.1 and p. 335; Mok Propositions
  7.1.2–7.1.3): `occurs` (the map `π ↦ π_M` is onto), the decomposition
  `dec` of the induced module into its constituents, the pairing values
  `base_sign`, the signs `sign_sign` (`ε(π_M) = ±1` and depends only on
  `π_M`), and `local_relation`, the operator form of (6.4.8) and of Mok
  (7.1.5): `R_P(w_x, π̃_M, φ)` acts on the constituent `π` by the scalar
  `ε(π_M) ⟨x, π⟩`. Taking traces of this operator statement is what
  `expansion_eq` proves.
- `torsor` is the compatibility at the base point:
  `⟨x₀ x_M, π⟩ = ⟨x₀, π⟩ ⟨x_M, π_M⟩` for `x_M ∈ S_{φ_M}`, using the simply
  transitive action of `S_{φ_M}` on `S_{φ,ell}` (Arthur p. 335).

The module does not prove the local intertwining relation `ε(π_M) = 1`, does
not carry out the Fourier argument of Lemma 6.4.2, and does not globalize. It
also does not package the data into a family over several real places.
