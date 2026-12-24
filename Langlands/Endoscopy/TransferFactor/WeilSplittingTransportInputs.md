# Twist data and pinning transports for two admissible choices

Module `Langlands.Endoscopy.TransferFactor.WeilSplittingTransportInputs`, namespace
`Langlands.Endoscopy.TransferFactor`. It proves auxiliary results and states no new Prop. Its
main theorem, `Weil.exists_twistData_pinningTransport`, takes four Prop-valued statements of the
Library as explicit hypotheses and concludes the body of
`Weil.SplittingChangeTransportStatement` (module
`Langlands.Endoscopy.TransferFactor.WeilSplittingTransport`).

## Source

R. P. Langlands and D. Shelstad, *On the definition of transfer factors*, Math. Ann. 278 (1987),
219–271, §2.6, (2.6.1) and (2.6.2). In (2.6.1) two Γ-splittings of `Ĝ` are conjugate by an
element of `Ĝ` that may be taken Γ-invariant (LS cite Kottwitz for this). In (2.6.2) a change of
the Borel subgroup containing `T` is given by a Weyl element. In the Library the conjugacy of
pinnings with a conjugator fixed by a common Weil section is the Prop
`Cover.PinnedDualGroup.SplittingConjugacyStatement` (module `Cover.PinnedDualGroupChange`). It is
used here as a hypothesis.

## The Galois action on a root pairing

The action comes from `Langlands.Endoscopy.TransferFactor.ChiEmbeddingMultiplicativeProof`,
namespace `IsGaloisRootPairing`. The following formulas hold for
`hP : IsGaloisRootPairing ρX ρY P` (a root pairing `P` over `ℤ` whose roots and coroots are
permuted together by representations `ρX`, `ρY` of a group `Γ` that preserve the pairing).

* `rootIdx σ i` is the index of the root `ρX(σ) α_i`, chosen from the field `root` of `hP`.
  `root_rootIdx` and `coroot_rootIdx` record that the root and the coroot of that index are
  `ρX(σ) α_i` and `ρY(σ) α_i^∨`. `rootIdx_mul` and `rootIdx_one` follow from the injectivity of
  the roots.
* `rootPerm σ` is this permutation of the indices, with inverse `rootIdx σ⁻¹`.
* `bijective_apply` gives the bijectivity of each `ρ(σ)` with inverse `ρ(σ⁻¹)`.
* `aut σ : RootPairing.Aut P` acts by `ρX(σ)` on characters, by `ρY(σ⁻¹)` on cocharacters (the
  coweight map of a root pairing automorphism goes in the opposite direction) and by
  `rootPerm σ` on indices. The transpose condition is the invariance of the pairing.
* `autHom : Γ →* RootPairing.Aut P` is `σ ↦ aut σ`, and `autHom_coweightMap` says that its coweight
  map at `σ` is `ρY(σ⁻¹)` (by definition).

## Twist data from a χ-data embedding

`twistData_of_isChiEmbedding`: let `(j, x, s)` be a pinned splitting of a dual group `grp`
(`IsDualSplitting grp P b j x s`) with unique simple Tits elements (`DualTits.SimpleLifts`). Let `δ`
satisfy `(δ σ).coweightMap = ρY(σ⁻¹)`. If `(j, x, s)` carries a χ-data embedding
(`IsChiEmbedding grp P b ρX ρY q χ j x s c`), then `DualTits.TwistData grp P b ρY δ q j x s` holds.

*Proof.* The first three fields of `TwistData` are the hypotheses. For the last one, fix `w`. The
Galois–Weyl twist clause of `IsChiEmbedding` at `w` gives a Weyl element `ω` and a Tits element
`m` of `ω`, together with the action of `m s(w)` on `j(T̂)`: there it is the twist by `ρY(q w)`.
By the uniqueness of simple Tits elements (`DualTits.eq_tits`), `m` is the Tits product of `ω`.
`DualTits.tits_conj` gives the action of that product on `j(T̂)`, by `weylDual P ω`. Cancelling
`m` leaves the action of `s(w)` on `j(T̂)`: the twist by `ρY(q w)` followed by a Weyl element.
This is the last field of `TwistData`.

## The main theorem

`Weil.exists_twistData_pinningTransport` has these hypotheses:

* `hT : DeltaIIITwoChoiceTitsStatement` (module `TransferFactor.WeilCoherenceTits`): the
  Γ-splittings of an admissible choice have reduced root pairings and unique simple Tits elements;
* `hS : Cover.PinnedDualGroup.SplittingConjugacyStatement`;
* `hE : Cover.PinnedDualGroup.SimpleTitsExistsStatement`;
* `hR : Weil.RegularChoiceSplittingRealizationStatement` (module
  `TransferFactor.WeilSplittingTransportRealization`): at strongly regular `γ_G`, the
  Γ-splittings of an admissible choice are the pinnings of pinned dual groups in
  `L.toMatrixLGroup` and in `D.group`, with `s₀` and `sH` as pinned Weil sections;
* `hD : Weil.IsQuasiSplitTransferData …`;
* a strongly regular `γ_G` (`hreg`), an admissible choice `c` (`hc`), and the admissibility of
  `{c with sT, base, baseH, dualTorus, rootHom, rootHomH}` (`hc'`).

Its conclusion is the body of `Weil.SplittingChangeTransportStatement` for these data.

*Proof.* On the side of `ᴸG`:

1. The field `deltaIIITwo` of `hc` and of `hc'` gives the Galois root pairing `hP` of
   `c.rootDatum`. It also gives the pinned splittings and the χ-data embeddings of the two
   Γ-splittings `(c.dualTorus, c.base, c.rootHom, s₀)` and `(dualTorus, base, rootHom, s₀)`.
2. `hT`, applied to `c` and to the new choice, gives reducedness and the unique simple Tits
   elements. `twistData_of_isChiEmbedding` with `δ = hP.autHom` then gives both `TwistData`
   clauses.
3. `hR`, applied with `hreg` to `c` and to the new choice, gives pinned dual groups `D_c`, `D_c'`
   on `L.toMatrixLGroup`, with `s₀` as a pinned Weil
   section and with torus and simple root embeddings equal to those of the two Γ-splittings.
4. `Weil.exists_conj_dualTorus_of_isQuasiSplitChoice` (module
   `TransferFactor.WeilDualTorusConjugacy`, using `hE`) gives `g₀` with `(g₀, 1) ∈ D.group` that
   conjugates `c.dualTorus` to `dualTorus`. Since `D.group ≤ L.group`, `g₀` is an element of
   `L.dual`. This is the torus hypothesis of `hS`, with Weyl element `1`.
5. `hS` gives `g ∈ L.dual`, a Weyl element `ω` and a transport `D_c → D_c'` with
   `s₀(w) g = g s₀(w)`. Its fields `mem_base_iff`, `torusEmbedding_eq` and `rootEmbedding_eq`,
   rewritten with step 3, are the fields of `Cover.CanonicalEmbedding.IsPinningTransport`. The
   commutation gives `s₀(w) = g s₀(w) g⁻¹`.

On the side of `𝓗` the same steps run with `c.rootDatumH`, `sH` and the dual group `D.group`. The
field `dualH` of `hD` gives the matrix L-group structure on `D.group` that `hR` needs, and
`g₀ ∈ D.group` is used directly.
