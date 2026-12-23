# Proof of the transport of χ-data embeddings

Module `Langlands.Endoscopy.Cover.ChiEmbeddingTransportProof`. The theorem
`Langlands.Endoscopy.Cover.chiEmbeddingTransport` proves
`Langlands.Endoscopy.Cover.ChiEmbeddingTransportStatement` (see
[the statement](FiniteDescent.md); the χ-data embeddings are those of Langlands–Shelstad,
*On the definition of transfer factors*, Math. Ann. 278 (1987), §2.6, as formalized in
`Langlands.Endoscopy.TransferFactor.ChiEmbedding`).

The statement says: if `eX : X ≃ X'` and `eY : Y ≃ Y'` satisfy `IsPairingTransport`, the bases
`b`, `b'` have the same support, `χ'_{eX α} = χ_α` on `W_{+α}` for every `α ∈ X`, and
`j' ∘ dualTransport eY = j`, then `s₀` is a Γ-splitting (`IsDualSplitting`) for the first data
if and only if for the second, and `c` is the matrix part of a χ-data embedding
(`IsChiEmbedding`) for the first data if and only if for the second.

## Route

Every result is proved in one direction only, from the first data to the second, in the
namespace `IsPairingTransport` (with `h : IsPairingTransport q q' ρX ρY ρX' ρY' P P' eX eY`).
The reverse direction applies the same results to the inverse transport:

- `IsPairingTransport.symm`: `(eX⁻¹, eY⁻¹)` transports the second data to the first.
- `IsPairingTransport.chi_symm`: the hypothesis on χ-data gives `χ_{eX⁻¹ α'} = χ'_{α'}` on
  `W_{+α'}`, because `eX` carries the stabilizer `W_{+α}` to `W_{+eX α}`
  (`IsPairingTransport.plusStabilizer_eq`).
- `dualTransport_symm_spec`: `j ∘ dualTransport eY⁻¹ = j'`.

The final theorem `chiEmbeddingTransport` combines `IsPairingTransport.isDualSplitting` and
`IsPairingTransport.isChiEmbedding` for `h` and for `h.symm`.

### Basic transport facts

- `dualTransport_surjective`, `dualTransport_comp`: `dualTransport eY` is onto, and it carries
  the dual `t ↦ t ∘ f` of an endomorphism `f` of `Y` to the dual of `f'` when
  `eY ∘ f = f' ∘ eY`.
- `IsPairingTransport.plusStabilizer_eq`, `pmStabilizer_eq`: the stabilizers `W_{+α}` and
  `W_{±α}` of `α` and of `eX α` agree, since `eX` intertwines the actions.
- `IsPairingTransport.reflection_apply`, `coreflection_apply`: `eX` and `eY` intertwine the
  reflections and coreflections of `P` and `P'` of the same index (from the transport of roots,
  coroots and the pairing).
- `IsPairingTransport.weylWord_smul`, `weylWord_eq`: a word in the simple reflections acts on
  `X'` through `eX` as on `X` (induction on the word), so two words with the same product in the
  Weyl group of `P` have the same product in the Weyl group of `P'`; a Weyl group element is
  determined by its action on `X` (`weylGroup_ext`, from injectivity of the weight map).
- `IsPairingTransport.dualTransport_coreflection`, `dualTransport_galois`,
  `dualTransport_tensorPoint`: `dualTransport eY` intertwines the coreflections, the Galois
  action and the points `z ⊗ α` of the dual tori (`tensorPoint`).
- `isDualRootHom_transport`: root homomorphisms for `j` and the cocharacter `y` are root
  homomorphisms for `j'` and `eY y`.

### Γ-splittings

`IsPairingTransport.isDualSplitting` checks the clauses of `IsDualSplitting` one by one. The
clauses about the dual torus (membership in `grp`, injectivity of `j'`, the centralizer, the
conjugation action of `s₀(w)` preserving the torus) follow from `j' ∘ dualTransport eY = j` and
surjectivity of `dualTransport eY`. For the roots of the torus, write a nonzero `y' ∈ Y'` as
`eY y`: by `isDualRootHom_transport` it carries a nontrivial root homomorphism for `j'` if and
only if `y` does for `j`, that is, if and only if `y` is a coroot of `P`, and the coroots of `P'`
are the images under `eY` of those of `P` (`IsPairingTransport.coroot`). The root homomorphisms
`x i` of the simple indices transport by `isDualRootHom_transport`; their injectivity and their
permutation by `s₀` carry over because `b` and `b'` have the same support. Membership of
`(s₀ w, w)` in `grp` and multiplicativity of `s₀` do not involve the lattices.

### Tits elements and Galois twists

- `IsPairingTransport.isDualSimpleTitsElement`: a simple Tits element
  `m = x_i(1) u(-1) x_i(1)`, with `u` a root homomorphism for `-α_i^∨` and `m` acting on the
  torus by the coreflection of index `i`, is one for the second data with the same `u`, by
  `isDualRootHom_transport` (`eY(-α_i^∨)` is the negative of the coroot of `P'`) and
  `dualTransport_coreflection`.
- `IsPairingTransport.isDualTitsElement`: a Tits element `m` of `ω` for `P`, the product of
  simple Tits elements along a word `l` in `b.support` of minimal length with product `ω`, is a
  Tits element for `P'` of the product `ω'` of the same word in the Weyl group of `P'` (the
  same list of indices, read in `b'.support`). Minimality of the length of `l` transports by
  `weylWord_eq` for the inverse transport: a word in `b'.support` with product `ω'` has product
  `ω` in the Weyl group of `P`, so it is not shorter than `l`.
- `IsPairingTransport.isGaloisWeylTwist`: the condition
  `m s₀(w) j(t) s₀(w)⁻¹ m⁻¹ = j(t ∘ ρY(q w)⁻¹)` transports, with the Tits element of
  `isDualTitsElement`, by `dualTransport_galois`.

### χ-data and the cochain `r_p`

- `IsPairingTransport.pairingRootFinset_eq`: the finite set of roots of `P'` is the image under
  `eX` of that of `P`.
- `IsPairingTransport.isWeilChiDatum`: the χ-datum conditions of `IsWeilChiDatum`
  (multiplicativity on `W_{+α}`, `χ_{-α} = χ_α⁻¹`, Galois equivariance, and the condition for
  symmetric roots) transport, using that `W_{+α}` is stable under the relevant operations
  (`neg_mem_plusStabilizer`, `conj_mem_plusStabilizer`, `mul_self_mem_plusStabilizer`).
- `IsPairingTransport.isChiChoice`: the choices of `IsChiChoice` transport to
  `Λ' = eX(Λ)`, `S' = S ∘ eX⁻¹`, `v₀' = v₀ ∘ eX⁻¹`, `v₁' = v₁ ∘ eX⁻¹`.
- `IsPairingTransport.basePositive_iff`, `choiceGauge_iff`: positivity with respect to the base
  and the gauge defined by the choices are the same for `α` and `eX α`.
- `IsPairingTransport.gaugeSign_transport`, `orbitCochain_transport`, `chiCochain_transport`:
  `dualTransport eY` carries the gauge sign, the orbit cochains and the cochain `chiCochain`
  of the first data to those of the second data with the transported choices. The orbit
  cochain uses values `χ_α(u)` only at elements `u` of `W_{+α}`, the cocycles of the coset
  representatives (`mul_inv_cosetRep_mem`, `cosetCocycle_mem`), where the two χ-data agree.

### χ-data embeddings

`IsPairingTransport.isChiEmbedding`: from a χ-data embedding with matrix part `c` for the
first data, with choices `Λ, S, v₀, v₁`, the transported χ-datum, the transported choices, and
for each `w` the Weyl element `ω'` and Tits element `m` of `isGaloisWeylTwist` give a χ-data
embedding for the second data with the same `c`: the identity
`c(w) = j(r_p(w)) m s₀(w)` becomes `c(w) = j'(r'_p(w)) m s₀(w)` by `chiCochain_transport` and
`j' ∘ dualTransport eY = j`.
