# Common coordinates of the mixed scalar equation from a Weil family

This module builds the structure `MixedScalar.Coordinates L c C` of the module
`MixedScalar` (the common coordinates on the original blocks and their
replacements in the mixed case (4c) of Lemma 7.2.3 of Atobe–Gan–Ichino–Kaletha–Mínguez–Shin,
*Local intertwining relations and co-tempered A-packets*, §7.6) from a Weil family of the
inducing labels and explicitly named remaining data.

## Declarations

- `trace_arthurBlock τ l m w d a`: the trace of the product-basis matrix
  `arthurBlock τ l m ((w,d),a)` of `τ ⊠ S_l ⊠ S_m` is
  `tr τ(w,1) · tr S_l(d) · tr S_m(a)`, where `S_n` is `GlobalGL.arthurHom n`.
  The proof writes the trace as a sum over `(Fin h × Fin l) × Fin m` and
  factors it.

- `MixedScalar.Coordinates.ofFamily names U δ size pres infinitesimal source catalog`:
  coordinates whose representations are `U.rep` for a family
  `U : c.blocks.WeilFamily` (module `StarWeilShape`). The fields are filled as follows.
  - `names := names`, `b := δ`, `size := size`, `ρ := U.rep`;
  - `H := JacquetBasisA.ofFamily U pres infinitesimal source` (module `JacquetBasis`),
    so `H.m = c.X.dim` and `H.ρ = U.rep` hold by definition;
  - `traces j w` is `WeilFamily.agrees` at the Deligne argument `1`;
  - `catalog := catalog`, the character identity of the table block
    `names.block (b,l,m)` with `U.rep b ⊠ S_l ⊠ S_m` on every smaller pair `P`.

- `MixedScalar.Coordinates.occurs`: every label `b` with some `(b,n)` in the
  original parameter `c.X.φ₀` is the label `c.blocks.label j` of an inducing
  block; this reads the equation `c.blocks.blocks` describing `c.X.φ₀` as the
  multiset of labels and lengths of the inducing blocks.

- `MixedScalar.Coordinates.ofBasis names δ size pres infinitesimal source catalog`:
  the same construction with `U := c.blocks.weilFamily`, where the catalog
  hypothesis names no Weil model: the trace of the table block `names.block (b,l,m)`
  at `((w,d),a)` is required to be
  `traceFunction (representative (c.blocks.basis b)) (move w) · tr S_l(d) · tr S_m(a)`,
  with `move` the field identification of the smaller pair. The proof finds the
  inducing block of `b` by `occurs`, rewrites the target by `trace_arthurBlock`
  and evaluates the trace of `U.rep b` by `ModelsWeil.trace` from the
  realization field of the family.

## Inputs that remain

The constructions take as hypotheses exactly the data that no declaration of
the Library produces in this setting: the block names `MixedKeys.Names c` with
the catalog character identity, a standard-module label `δ` of degree
`c.X.dim C.ρ` whose ordinary Weil representation has the single constituent
`c.blocks.basis C.ρ`, the presentation `pres` of the residual key, and the
infinitesimal comparison `JacquetGamma.Infinitesimal c.X.D.factors`.
