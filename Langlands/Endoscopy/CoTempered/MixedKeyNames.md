# Names of the tensor blocks from their characters

In the mixed case (4c) of Lemma 7.2.3 of Atobe–Gan–Ichino–Kaletha–Mínguez–Shin,
*Local intertwining relations and co-tempered A-packets*, §7.6, the auxiliary
parameters are built from the blocks `ρ_b ⊠ S_l ⊠ S_m` of the catalog, where `ρ_b`
is the Weil class attached to the label `b`. The structure `MixedKeys.Names c` of
the module `MixedKeys` records the names of these blocks. This module derives the
fields `original`, `swap` and `dim` of `Names` from one character identity
`TensorTraces`. It also builds the coordinates `MixedScalar.Coordinates` of the
module `MixedScalarCoordinates` from such names, and derives the degree of the
cuspidal label `δ` of `C.ρ` from its Weil class.

## Declarations

- `trace_tensorFormula h s a`: if `ψ` is given by the tensor formula
  `GlobalGL.TensorFormula m n φ ψ`, then `tr ψ(s,a) = tr φ(s) · tr S_n(a)`. The
  proof writes the trace over `Fin (m·n)` as a sum over `Fin m × Fin n` and
  factors it.
- `trace_arthurHom_one d`: `tr S_1(d) = 1`.
- `trace_unit`: the identity of `ComplexGL n` has trace `n`.
- `trace_at_one ψ`: an `A`-parameter of dimension `n` has trace `n` at the
  identity `((1,1),1)`.
- `trace_of_constituents simple h w`: if `τ : G →* ComplexGL n` is irreducible and
  `matrixConstituents τ = {b}`, then `tr τ(w) = traceFunction (representative b) w`.
  The proof identifies `basisOf` of the continuous object with `b`
  (`weilConstituents_irreducible`) and transports the trace along the
  equivalence given by `basisOf_eq_iff`. It is the argument of `ModelsWeil.trace`
  (module `StarWeilShape`) without the Deligne variable.

In the namespace `MixedKeys`, for a case `c : StarPacketCase R S W ok`:

- `Relevant c b`: `b = c.X.block ∨ ∃ n, (b,n) ∈ c.X.φ₀`. These are the GL label and
  the labels of the original parameter, the labels on which `Names` constrains
  the blocks.
- `TensorTraces c block`: for every relevant label `b`, all `l m : ℕ+`, every key
  `x`, every coordinates `e : StarCoordinates c.X.D.factors x.G c.T.base` of the
  Weil group of `x.G`, and all `w d z`,
  `tr (B.block x.G _ (block (b,l,m)))((w,d),z) =
  traceFunction (representative (c.blocks.basis b)) (e.move w) · tr S_l(d) · tr S_m(z)`.
  So `block (b,l,m)` has the character of `ρ_b ⊠ S_l ⊠ S_m`. Any two such
  coordinates have the same `move` (by `StarCoordinates.agrees`), so the
  quantifier over `e` asks for one identity per key.
- `label_mem j`: `(c.blocks.label j, arthurDim of block j)` lies in `c.X.φ₀`
  (from `c.blocks.blocks`).
- `trace_residual j w d z`: the character of the inducing block `j` at
  `c.pres.residual` is
  `traceFunction (representative (c.blocks.basis (c.blocks.label j))) (c.T.field₀.move w)
  · tr S_n(z)`, with `n` the Arthur dimension of the block. The proof combines
  `c.blocks.identifies`, the tensor formula of `c.blocks.block j`,
  `ModelsWeil.trace` (module `StarWeilShape`) for its Weil part, which has trivial
  Deligne action (`c.blocks.trivialDeligne`), and `c.blocks.weil j`.
- `original_of_tensor cat tensor j`: with `cat : BlockTraceCatalog B` (blocks are
  determined by their characters at a key), the block named
  `(c.blocks.label j, 1, n)` is the inducing block `j`. Both characters at
  `c.pres.residual` are compared through `trace_residual` and
  `trace_arthurHom_one`. The Weil coordinates are compared through
  `StarCoordinates.agrees`.
- `swap_of_tensor cat tensor flip flips b hb l m`: if `flip` exchanges the two
  copies of `SL₂` in the characters (`flips`), then
  `flip (block (b,l,m)) = block (b,m,l)` for relevant `b`.
- `label_of_mem hb`: a label of an original block is the label of an inducing block.
- `basis_dim_original j`: the character of `ρ_b` at `1` is `c.X.dim b` for
  `b = c.blocks.label j`. It is read from `trace_residual` at the identity,
  `ECR.Catalog.dim = lDim · arthurDim`, and `c.blocks.dim`.
- `dim_eq tensor b hb l m`: `dim (block (b,l,m)) = tr ρ_b(1) · l · m` in `ℂ`.
- `basis_dim_gl tensor gl`: if the block named `(c.X.block, 1, b)` is the GL block
  `c.pres.gl c.T.j`, then `tr ρ_{c.X.block}(1) = c.X.dim c.X.block`. The GL block
  has dimension `h · a · b` (`c.T.ldim`, `c.T.adim`) with `a = 1` (`c.X.gl`), and
  `c.X.dim c.X.block = h` (`c.blocks.dimGL`).
- `dim_of_tensor tensor gl b hb l m`: `dim (block (b,l,m)) = c.X.dim b · l · m` for
  relevant `b`.
- `Names.ofTensor block cat tensor flip flips gl self good χ square det`: the names
  with these blocks and this `flip`. The field `original` is `original_of_tensor`,
  `swap` is `swap_of_tensor` and `dim` is `dim_of_tensor`. The fields `gl`, `self`,
  `good`, `χ`, `square` and `det` are the corresponding arguments.

In the namespace `MixedScalar.Coordinates`, for `c` over the operators
`L.ops K` of a local system:

- `ofTensor names tensor δ size pres infinitesimal source`: the coordinates
  `ofBasis` of the module `MixedScalarCoordinates`. Its catalog hypothesis is
  `tensor` at the key `P.p.residual` of each pair `P`, with the coordinates
  `(c.T.field.atRank P.change.same).atRank P.p.same`.
- `ofSource names tensor δ source pres infinitesimal`: `ofTensor` with the
  hypothesis `size : (S.deg δ).val = c.X.dim C.ρ` proved from
  `source : matrixConstituents (c.mark.ordinary.weil δ) = {c.blocks.basis C.ρ}`.
  The label `C.ρ` occurs in `c.X.φ₀` (`C.mem` at `C.d`), so it is the label of an
  inducing block `j` (`label_of_mem`). By `trace_of_constituents` at `1`, with
  `c.mark.ordinary.simple δ`, the degree `S.deg δ` is the character of
  `c.blocks.basis C.ρ` at `1`. By `basis_dim_original j` this character is
  `c.X.dim C.ρ`. For labels `Z : StarRowLabels c` (module `StarMatchedRow`),
  `Z.ordinary δ` gives `source` whenever `Z.Z.f δ = C.ρ`.

## Remaining inputs

`TensorTraces` asserts that the catalog contains a block with the character of
`ρ_b ⊠ S_l ⊠ S_m` for every relevant label and all `l m`. The Library does not
prove this completeness of the catalog. The fields `gl`, `self`, `good`, `χ`,
`square`, `det` of `Names` also remain inputs of `Names.ofTensor`.
