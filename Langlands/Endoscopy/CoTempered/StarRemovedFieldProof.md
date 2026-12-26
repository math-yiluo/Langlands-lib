# Constructing the removed parameters by change of basis

`starRemovedField` proves `StarRemovedFieldStatement` from the module
`Langlands.Endoscopy.CoTempered.StarRemovedField`. It keeps the hypotheses
and universe parameters of that statement. The statement packages the
parameters of the discarded blocks in the good-parity reduction of AGIKMS,
*Local intertwining relations and co-tempered A-packets of classical groups*
(arXiv:2410.13504v3), §7.1. The Lean proof does not choose anything new. It
builds `RemovedParameters H` field by field from the data of the
`StarCommonField`, the labels `Y : StarBadLabels A p.residual` and the
domain hypothesis. Its main step is a change of basis that carries the
tensor model of a discarded block over to segment coordinates.

The proof uses three lemmas on `StarFieldModels` from
`Langlands.Endoscopy.CoTempered.StarFieldProof`:

* `residual_co`: the inducing key `p.residual` of a co-tempered presented
  key is co-tempered;
* `first_trivial`: the Deligne `SL₂` acts trivially on the first factor of
  every block of a presented co-tempered key;
* `at_key`: table traces at a key equal the traces of the common
  representatives in the common Weil coordinate.

## Auxiliary lemmas

The five lemmas below are private and lie in the namespace
`StarCommonField`.

**`transport_tensor`.** Let `φ`, `φ'` be L-representations of the Weil
subgroup of degrees `m`, `m'` with equal characters. Let `ψ` be an
A-representation that satisfies the tensor formula
`TensorFormula m n φ ψ`. Then some A-representation `ψ'` satisfies
`TensorFormula m' n φ' ψ'` and has the same traces as `ψ`. The Lean proof
goes as follows.

1. The characters agree at the identity, which gives `m = m'`.
2. `CompleteReducibilityStatement`, proved by `completeReducibility`, makes
   `φ` and `φ'` semisimple. `class_eq_of_character_eq` then gives
   `lClassOf φ = lClassOf φ'`.
3. The tensor formula determines every matrix entry of `ψ`. Comparing it
   with `tensorFormula_blockRep` shows that `ψ` is the block
   representation `blockRep n φ`.
4. `blockClass n` is the map induced by `blockRep n` on classes. So the
   classes of `blockRep n φ` and `blockRep n φ'` agree. This gives an
   invertible `g` with `g * ψ t = blockRep n φ' t * g` for all `t`.
5. The A-part of `ParameterConjugationStatement`, proved by
   `parameterConjugation`, shows that the A-parameter property `IsA` passes
   along this conjugation. Hence `blockRep n φ'` is an A-representation,
   and we take it as `ψ'`.
6. `tensorFormula_blockRep` gives the tensor formula for `ψ'`. Its traces
   agree with those of `ψ` because `ψ t = g⁻¹ * ψ' t * g` and the trace is
   invariant under conjugation (`trace_units_conj'`).

So the string identity holds although the two models need not be the same
matrices in one basis.

**`tensor_one`.** If `TensorFormula m n φ ψ` holds and `n = 1`, then the
associated L-representation `associatedArtinRep ψ` has the character of
`φ`. The value of `associatedArtinRep ψ` at `z` is `ψ` evaluated at `z` and
the norm diagonal of its Weil coordinate. Write the trace over the product
basis `Fin m × Fin 1`. The tensor formula gives the diagonal entries as
those of `φ z` times an entry of the one-dimensional Arthur factor, and
`arthurEntry` in length one equals `1`.

**`central_trace`.** For `E : StarSegmentData P S` and a label `ρ`, the
character of `E.segment (HalfSegment.central ρ 1)` at `(w,d)` is the trace
of `E.weil ρ w`. This follows from the field `formula` of
`E.coord : SegmentCoordinates`, because the segment has midpoint `0` and
length `1`: the norm power is `1` and the Arthur entry is `1`.

**`compatible`.** Let `M : StarFieldModels P B` and
`C : BlockParameters B P.lift` with `C.rep = M.rep`. Let `e` be a Weil
coordinate at a key `x` with `(e w).val = P.base (ground x.G w)` for all
`w`. Then `C.Compatible x e`. The field `M.agrees` gives the same value for
the common Weil map at `x`, so the two maps agree. Then `C.rep = M.rep` and
`at_key` give the required equality of traces.

**`middle`.** Every segment in the zero-exponent part
`centralPart ((B.P x).bad.bind (starString B label))` equals
`HalfSegment.central s.ρ 1`. Such a segment lies in some
`starString B label b = HalfMultisegment.gl (label b) 1 n`. Hence it is a
translate `⟨label b, n - 1 - 2j, 1⟩` of length `1`. Membership in the
central part means that its midpoint is `0`.

## Assembly

Take the data of the statement and decompose `A` into its place `P`, its
models `M`, its block parameters `C` with `C.rep = M.rep` and its segment
data `E`. The domain hypothesis `A.domain (L.ops K) H` gives the following:

* `X.factors.place T.base = P`, which is substituted throughout;
* `H.ordinary.weil = E.weil` and `H.ordinary.segment = E.segment`, which
  come from the two `HEq` hypotheses.

All keys are presented, by `L.presents`. `residual_co` makes `p.residual`
co-tempered. Let `D` be `((L.table K).P p.residual).bad.bind (starString
(L.table K) Y.label)`.

* **Segment coordinates.** Rewriting `E.coord` along the two equalities
  gives `SegmentCoordinates S X.factors.lift H.ordinary.weil
  H.ordinary.segment`.
* **Strings.** Let `A'` be segment parameters with
  `A'.rep = H.ordinary.segment`, and let `b` be a bad block of
  `p.residual`. The witness for `C.String A' b (starString _ Y.label b)` is
  the label `Y.label b`, Arthur length `a = 1` and `n` the Arthur dimension
  of `b`; the multisegment identity holds by definition. Rewrite `A'.rep`
  to `E.segment` and `C.rep` to `M.rep`, and apply `transport_tensor` to
  `φ = M.first b`, `φ' = E.segment (HalfSegment.central (Y.label b) 1)` and
  `ψ = M.rep b` with the tensor formula `M.tensor b`. It remains to compare
  characters at `(w,d)`. The block `b` is a block of the co-tempered
  presented key `p.residual`. By `first_trivial`, `(M.first b)(w,d)` does
  not depend on `d`, so it equals the value
  `wdWeil (artinNorm _ _) (M.first b) w` on the norm graph. The trace
  hypothesis `Y.weil` identifies its trace with the trace of
  `E.weil (Y.label b) w`. By `central_trace` this is the character of the
  central segment of length one.
* **Zero-exponent part.** Let `s` be in `centralPart D`. `Y.central` gives
  Arthur dimension one for `Y.idx s`, and gives the trace of the first
  factor of `Y.idx s` at `(w,d)` as the trace of `E.weil s.ρ w`. The
  component `(C.piece (Y.idx s)).2` is `associatedArtinRep (M.rep (Y.idx s))`.
  By `tensor_one`, its character is that of `M.first (Y.idx s)`. By
  `central_trace` and `middle`, the trace of `E.weil s.ρ w` is the character
  of `E.segment s`, that is, of `H.ordinary.segment s`.
* **Compatibility.** `compatible` applies at `p.residual` with the
  coordinate `T.field₀.move` and its field `agrees`. It also applies at
  `H.ordinary.key` with `H.ordinary.coord.move` and its field `agrees`.

These fields, with rank `Y.rank`, multisegment `D`, GL model `Y.model`,
block parameters `C`, strings `starString (L.table K) Y.label` and index
`Y.idx`, form `RemovedParameters H`. The field `removed` holds by
definition of `D`. The six identities of the conclusion hold by
reflexivity.

The main theorem carries the finite heartbeat limit `2200000`. Its axioms
are `propext`, `Classical.choice` and `Quot.sound`.
