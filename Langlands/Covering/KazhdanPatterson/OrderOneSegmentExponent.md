# The reducibility exponent of a degree-one cuspidal segment

The module `Langlands.Covering.KazhdanPatterson.OrderOneSegmentExponent` works with
the covers `(K s).pointwiseMul (determinantTwist H c)` of `GL_s(F)` by
`rootsOfUnity 1 F`, the trivial group. There `orderOneToLinear` transports genuine
representations of a cover to ordinary smooth representations of `GL_s(F)`. The
module proves that the reducibility exponent `s₀` of an irreducible quasicuspidal
genuine representation `ρ` of the cover of `GL_r(F)` (`IsKPReducibilityExponent`)
is `1`. In particular the step `Δ.val.exponent` of every cuspidal segment
`Δ : KPCuspidalSegment` is `1`.

All declarations are stated for an arbitrary rank `r` and base `ρ`. The segment
results are instances of them.

## Declarations

- `orderOneBaseTransport ρ hi hq`: the ordinary supercuspidal representation `A`
  obtained by projection transport of `ρ` (`orderOneSupercuspidal`).
- `orderOneBaseTwist ρ s`: the genuine twist `ρ ν ^ s` (`kpRealPowerTwist`);
  `orderOneBaseTwist_isIrreducible` shows that it is irreducible when `ρ` is.
- `orderOneBaseTransportNext ρ hi hq`: the ordinary twist `A ν`
  (`orderOneLinearCuspidalTwist 1`).
- `orderOneBasePair hr ρ`: the pair `(ρ, ρ ν)` on the two blocks of the shape
  `(r, r)` (`twoBlocksFamily`); `orderOneBasePair_isIrreducible` shows that both
  members are irreducible.
- `orderOneBasePairIso`: projection transport carries the pair `(ρ, ρ ν)` to the
  ordinary pair `(A, A ν)` (`twoBlockFactors`).
- `orderOneBasePair_linear_not_isIrreducible`: the ordinary normalized product of
  the transported pair is reducible.
- `orderOneInduction_iso_product`: for any block shape `B`, irreducible genuine
  blocks `π i` and a metaplectic tensor product `τ` of them
  (`IsGenuineMetaplecticTensorProduct`), the transport of the normalized induction
  of `τ` is isomorphic to the ordinary normalized product of the transported
  blocks.
- `orderOneInduction_isIrreducible_product`: under the same hypotheses, if the
  covered induction of `τ` is irreducible, then so is the ordinary product of the
  transported blocks.
- `orderOneReducibilityExponent_eq_one hr ρ hi hq s₀ hexp : s₀ = 1`.
- `orderOneSegment_exponent Δ : Δ.val.exponent = 1` for a cuspidal segment `Δ`.

## Proofs

**Transport of the pair.** The first block of `orderOneBasePairIso` is the
identity. The second block is `orderOneRealTwistIso` at `s = 1`, which identifies
the transport of `ρ ν` with the `|det|` twist of the transport of `ρ`. The
isomorphism of families is assembled block by block with `Pi.isoMk` and
`Fin.cases`.

**Ordinary reducibility.** `orderOneBaseTransportNext` is by definition the
`|det|` twist of `A`, so its class is `supercuspidalClassRealPowerTwist r 1` of
the class of `A`. The two-block reducibility theorem
`AllFieldBZ.Classification.twoBlockAdjacentProduct_not_isIrreducible` (Zelevinsky,
Proposition 1.11(b)) then says that `A × A ν` is reducible. The normalized product
functor applied to `orderOneBasePairIso` transfers this to the product of the
transported pair.

**Covered induction and ordinary product.** `orderOneLeviTensor_iso` identifies
the Levi transport of `τ` with the ordinary external tensor product of the
transported blocks. The first comparison of `orderOneParabolicFunctors`
identifies the transport of covered normalized induction with ordinary
normalized parabolic induction. Composing the two gives
`orderOneInduction_iso_product`. For the irreducibility statement, the transport
of an irreducible covered induction is irreducible by
`orderOneToLinear_isIrreducible_iff`, and irreducibility passes along the
isomorphism.

**The exponent.** `exists_orderOneMetaplecticTensor` supplies a map of
extensions `m`, a central character `ω` and a metaplectic tensor product `τ` of
the pair `(ρ, ρ ν)`. If the covered induction of `τ` were irreducible, then
`orderOneInduction_isIrreducible_product` would make the ordinary product of the
transported pair irreducible, contradicting
`orderOneBasePair_linear_not_isIrreducible`. So the covered induction is
reducible. The second clause of `IsKPReducibilityExponent` at `s = 1` gives
`1 = s₀` or `1 = -s₀`. The second case contradicts `0 < s₀`, the first clause.
`orderOneSegment_exponent` applies this to the base, the irreducibility and
quasicuspidality hypotheses and the exponent hypothesis of a cuspidal segment.

## Sources

Kaplan, Lapid and Zou, *Classification of irreducible representations of
metaplectic covers of the general linear group over a non-archimedean local
field*, Proposition 6.10, defines the reducibility exponent of an irreducible
cuspidal genuine representation, and §7.1 defines segments with it, pp. 1081–1082.
The retained journal PDF is `kaplan-lapid-zou-2023-classification`, SHA-256
`5441db142174fa200d1f75497283923a5f3121b9f900e537d18e4867d760c9d6`, PDF pp. 41–42.
[DOI 10.1090/ert/659](https://doi.org/10.1090/ert/659)

Zelevinsky, *Induced representations of reductive p-adic groups II*,
§1.11, Proposition (b), p. 175, gives the reducibility of `ρ × ρ'` for cuspidal
`ρ` and `ρ' ≅ ν ρ`. In degree one this fixes the covered step at `1`, which is
Zelevinsky's ordinary step. The retained PDF is `zelevinsky-1980-induced-ii`,
SHA-256 `663c79f2ee236626385d242d83107410c1a3291ba5584d4b8abee9cf8af428ac`,
PDF p. 12. [DOI 10.24033/asens.1379](https://doi.org/10.24033/asens.1379)
