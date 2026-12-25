# Constructing the bounded table of actual powers

`starPowerTable` proves `StarPowerTableStatement`, the
[construction of the bounded Jacquet table](StarPowerTable.md), with the
same universe parameters `t v k i g r o a w u z` and the same hypotheses.
The proof only combines the results packaged in `StarPowerLemmas`, the
Jacquet criterion and the data of `StarPowerGeometry`. These are the
comparisons of Atobe, Gan, Ichino, Kaletha, Mínguez and Shin,
[arXiv:2410.13504v3](https://arxiv.org/abs/2410.13504v3), §§7.2–7.6 and
Appendix C, which the statement takes as hypotheses. Its own Lean route
follows.

## Kinds in one family

The private lemma `kind_of_family` shows that two keys `x`, `y` of a packet
table `B` with `x.G.SameFamily y.G` have groups of the same kind:
`B.C.kind (B.P x).group = B.C.kind (B.P y).group`. The fields
`PacketTable.kind` and `PacketTable.group_eq` rewrite both sides to
`x.G.kind` and `y.G.kind`. Then a case analysis on the two indices
finishes the proof. `Index.SameFamily` is false for different
constructors, and `Index.kind` depends only on the constructor.

## Injective code, pairings and operators

Introduce the two hypotheses `lem : StarPowerLemmas` and the criterion,
then the data of the statement. Write `B` for the cut table
`(StarBounded.cut G.degree L).table K` and `A` for the
`StarPowerGeometry`.

- `lem.spectral`, applied to `L.TemperedInput G` and
  `StarSpectral.InRange (L.transfer K) G.degree`, gives in its first
  component the injectivity `code` of `TableOcc.code` on `B`.
- The local statement `paired` gives `B.PairingBijection x` for every
  tempered key `x` with `x.G.degree ≤ G.degree`. Write `x = ⟨J, rfl, ψ⟩`.
  The hypothesis `StarTablePairings L G` at `J` gives a bijective pairing
  on the uncut table. An occurrence of the cut table at a key is an
  original occurrence together with a proof that the degree of the key is
  at most `G.degree`, and it has the same label and pairing. Injectivity
  follows from the original one by `Subtype.ext`. Surjectivity attaches
  the degree bound to an original preimage.
- `lem.operators` (`StarJacquetActionStatement`), applied to the tower
  `A.tower`, the finite composition series `A.finite` and the nonzero
  segment models `A.nonzero`, gives in its first component operators `jac`
  with `actual : D.Actual jac`. These are the only operators used below.

## Top derivatives at present blocks

Let `σ` be an occurrence of `B` and `(ρ, d)` a block of `σ.param M` with
`2 ≤ d`. Write `n` for the number of copies `(σ.param M).count (ρ, d)`.

**Lowered key and shortening.** `A.lower` gives a tempered key `y` with no
bad blocks in the family of `σ.key.G` whose labels form
`lowerBlocks ρ d (σ.param M)`. The hypothesis on tempered block labels
supplies Weil coordinates and `TemperedBlockLabels` at `σ.key` and at `y`.
`lem.cut` (`StarJacquetCutStatement`), applied to these data, the block
trace catalog, the tower and the rank identity
`A.rank ρ : D.rank ρ = (basis ρ).1.val`, gives a `TableShortening` `C`
with `C.key = y`. It also gives the degree drop
`σ.key.G.degree = C.key.G.degree + n * (2 * D.rank ρ)` and `route`: every
residual group reached from `(B.P σ.key).group` after `n` successive cuts
of rank `D.rank ρ` equals `(B.P C.key).group`.

**Rank bounds.** The source satisfies `σ.key.G.degree ≤ G.degree` by the
subtype property of its occurrence in the cut table. The degree drop gives
`C.key.G.degree ≤ σ.key.G.degree`, so the target is again in range.
Therefore `paired` applies at both keys. It gives injectivity of the source
pairing and bijectivity of the target pairing.

**Determinant comparison.** Assume the target group is even orthogonal.
By `kind_of_family` the source group is even orthogonal as well. At each of
the two keys `A.action` gives a `B.EvenAction`. Keep its determinant twist
and the packet action. `A.regular` gives the regularity of the Haar
measures. `lem.twist` (`StarJacquetTwistStatement`) takes these data, the
component characters `A.signs` and the actual operators, with power `n`. Its
second component gives
`Nonempty (B.S.TwistComparison (B.packet σ.key) (B.packet C.key) (C.matrix jac))`.
Here `C.matrix jac` is by definition the divided coefficient
`coeff (jac ρ d) n` between the two group fibers. `Classical.choice`
extracts the comparison.

**Bilinear diagrams and the stable scalar recursion.** `A.diagrams`, at
the actual operators, `σ`, `(ρ, d)` and the shortening `C` in the same
family, gives a set `Z` of stable scalar data with
`Spectrum.ScalarDatum.Recursion Z`. At every occurrence vector `x` it also
gives two data `a, b ∈ Z` and a `Spectrum.JacquetDiagram` from the source
packet to the target packet. The selected copies are the source blocks
labelled `(ρ, d)`, and the target vector is `project C.row.f x`.
`JacquetDiagram.comparison` turns each diagram into a
`SplitComparison` whose factor is the product of the scalars of `a` and
`b`.
`ScalarDatum.Recursion.supported` shows by the recursion that every scalar
in `Z` equals one. It then removes both factors and yields
`B.S.SupportedIdentity (B.packet σ.key) (B.packet C.key) (project C.row.f) (C.matrix jac)`.

**Full power.** `lem.power` (`StarPacketPowerStatement`) is applied to
`C`, `code`, the actual operators, `route`, the two pairing facts and the
independence of characters at `C.key`. The independence is the second
component of `lem.independence` (`LocalIndependenceStatement`). The power
result also takes the determinant comparison and the supported identity.
Its second component is a `Top` derivative of
`tableSpectrum B M code jac` at `(σ, ρ, d)`.

## The table and the previous derivative

The `JacquetTable` `T` is `⟨M, code, jac, top⟩`. So `T.L = M` holds by
`rfl`, and `D.Actual T.jac` is `actual`. `JacquetTable.previous_of_restrict`
gives `T.Previous` from two inputs.

- The criterion `T.spectrum.system.Criterion` comes from
  `JacquetCriterionStatement` applied to `T.spectrum`. The square law for
  the generators is `TableOcc.gen_sq`, and the top derivatives are
  `T.top`.
- The restriction laws at a vanishing odd full power are
  `A.restrictions jac actual code`. They are stated for
  `tableSpectrum B M code jac`, which is `T.spectrum`.

The theorem raises `maxHeartbeats` to 2000000 for the elaboration of this
combination.
