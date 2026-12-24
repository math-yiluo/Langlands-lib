# Proof of the finite Galois descent of quasi-split choices

Module `Langlands.Endoscopy.Cover.QuasiSplitChoiceDescentProof`. The theorem
`Langlands.Endoscopy.Cover.quasiSplitChoiceDescent` proves
`Langlands.Endoscopy.Cover.QuasiSplitChoiceDescentStatement` (see
[the statement](FiniteDescent.md)): for admissible choices `c` of Langlands–Shelstad,
*On the definition of transfer factors*, Math. Ann. 278 (1987), §3
(`TransferFactor.IsQuasiSplitChoice`, over a separable closure `K` of a nonarchimedean local
field `F`), a connected reductive `G`, and a finite Galois extension `E ⊆ K` of `F` splitting the
torus `T = c.torus`, the lattices, root data, bases, χ-data, `a`-data and the `Δ_III₂` cocycle of
LS §3.5 descend to `E`.

## Route

The proof is the combination announced in the statement's Markdown. The theorem
`quasiSplitChoiceDescent_of` derives `QuasiSplitChoiceDescentStatement` from
`FiniteSplittingDescentStatement` and `DeltaIIITwoCocycleTransportStatement`, taken as
hypotheses. `quasiSplitChoiceDescent_of_finiteSplittingDescent` supplies the second from its
proof `deltaIIITwoCocycleTransport` (module
`Langlands.Endoscopy.Cover.DeltaIIITwoCocycleTransportProof`), and `quasiSplitChoiceDescent`
supplies the first from its proof `finiteSplittingDescent` (module
`Langlands.Endoscopy.Cover.FiniteSplittingDescent`). All universes are instantiated at the
single universe `u` of the statement.

`quasiSplitChoiceDescent_of` runs as follows, for the data of the statement.

1. `K` is a separable closure of `F`, so `K/F` is Galois (Mathlib's instance
   `IsSepClosure.isGalois`), and `FiniteSplittingDescentStatement` applies to `F ⊆ E ⊆ K` and
   `T`. It gives the isomorphisms `eX`, `eY` with `⇑eX = characterExtension F E K T` and
   `⇑eY = cocharacterLattice.towerExtension F E K T`, and, for the maximal torus
   `c.inclusion : T → G` (maximal by `c.isMaximal`, `G` connected reductive):
   - a root pairing `P` of `(G_E, T_E)` with the index type `rootFinset K c.inclusion` of
     `c.rootDatum`, with `IsSplitPairingOf c.inclusion P` and, for every action
     `q : W → Aut(K/F)`, `IsPairingTransport (finiteWeilMap F E K q) q … P c.rootDatum eX eY`;
     its input is that `c.rootDatum` is the root datum of `(G_K, T_K)`, which is the field
     `rootDatum` of `IsQuasiSplitChoice` (`IsSplitPairingOf` is `IsRootDatumOf` after base
     change, by definition);
   - a base `b` of `P` with `b.support = c.base.support`;
   - the restriction `chiRestriction F E K T c.chi` is χ-data over `E`, from the field `chiDatum`
     of `IsQuasiSplitChoice`;
   - `a`-data `aE` over `E` with `algebraMap E K (aE α) = c.aData (eX α)` at the roots, from the
     field `aDatum`.
2. The root pairing of `H` lies on the lattices of `T`; its pullback
   `PH = pairingPullback c.rootDatumH eX eY` to the lattices of `T_E`, with the base
   `bH = basePullback c.rootDatumH eX eY c.baseH`, has the same index type and
   `bH.support = c.baseH.support` (`basePullback_support`). The transport
   `IsPairingTransport (finiteWeilMap F E K q) q … PH c.rootDatumH eX eY` is
   `IsPairingTransport.pairingPullback`: its two action clauses are those of the transport of `P`
   (they do not involve the root pairing), and its pairing, root and coroot clauses hold by
   construction of the pullback.
3. For `a : W → T̂`, `DeltaIIITwoCocycleTransportStatement` applies to the data over `E`
   (root pairings `P`, `PH`, bases `b`, `bH`, `W` acting through `finiteWeilMap F E K q`,
   χ-data `α ↦ c.weilChi (eX α)`, dual torus embedding `c.dualTorus ∘ dualTransport eY`) and
   the data of `c` over `K`, with the same root homomorphisms `c.rootHom`, `c.rootHomH` and
   sections `s₀`, `sH`, and to the function `w ↦ dualTransport eY⁻¹ (a w)`. Its hypotheses hold:
   the transports of steps 1 and 2, the equalities of supports, and two identities that hold by
   definition: the χ-data over `K` at `eX α` are the χ-data over `E` at `α`, and
   `c.dualTorus (dualTransport eY t) = (c.dualTorus ∘ dualTransport eY) t`. Its first conclusion is the required equivalence, once
   `dualTransport eY (dualTransport eY⁻¹ t) = t` (`dualTransport_dualTransport_symm`, module
   `Langlands.Endoscopy.Cover.ChiEmbeddingTransportProof`) is substituted.

## Auxiliary declarations

For lattices `X`, `X'`, `Y`, `Y'` (additive commutative groups), isomorphisms `eX : X ≃ X'`,
`eY : Y ≃ Y'` and a root pairing `P'` on `(X', Y')`:

- `pairingPullback P' eX eY`: Mathlib's `RootPairing.map` of `P'` along `eX⁻¹`, `eY⁻¹` (as
  `ℤ`-linear isomorphisms) and the identity of the index type. Its roots are `eX⁻¹(P'.root i)`
  (`pairingPullback_root`), its coroots `eY⁻¹(P'.coroot i)` (`pairingPullback_coroot`) and its
  pairing is `⟨a, b⟩ = ⟨eX a, eY b⟩'` (`pairingPullback_toLinearMap`).
- `basePullback P' eX eY b'`: Mathlib's `RootPairing.Base.map` of a base `b'` of `P'` along the
  isomorphism `SplitExistence.rootPairingMapEquiv` of `P'` with its pullback, whose index map is
  the identity; hence `basePullback_support`: the support is that of `b'`.
- `IsPairingTransport.pairingPullback`: if `eX`, `eY` transport some root pairing to some root
  pairing on `(X', Y')` for actions through `q`, `q'`, they transport `pairingPullback P' eX eY`
  to `P'` for the same actions.
