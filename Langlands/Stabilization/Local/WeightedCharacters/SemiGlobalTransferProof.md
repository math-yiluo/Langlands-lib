# Proof of transfer of semi-global weighted characters

`semiGlobalTransfer` proves `SemiGlobalTransferStatement`, the proposition
and the remark of Mœglin–Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 2, X.4.8, p. 1200. The proof follows the argument there:
comparing the splittings of X.4.6 and X.4.7 (2) reduces the global identity
to the local identities for every Levi $\tilde L_v$, which X.4.5(ii) gives near
zero when the central character is unitary. Finite linear combinations of
tensor constituents follow by linearity, and the value at zero is a limit.

It uses three proved results, each imported from its proof module:

- `ArthurTerm.eq` (module `ArthurTrickProof`), the first clause of
  `ArthurTrickStatement`: every `ArthurTerm` has equal endoscopic and
  ordinary values;
- `semiGlobal` (module `SemiGlobalProof`), which proves `SemiGlobalStatement`
  (X.4.6);
- `placeTransfer` (module `PlaceTransferProof`), which proves
  `PlaceTransferStatement` (X.4.7 and VI.4.5(i)).

## The local comparison near zero

`LocalTransferFamily.on_span` proves, for each element of the span of the
generators, that its two evaluations `trans` and `orig` agree for all local
heights and tests at every regular parameter in a neighborhood of zero. On a
generator the neighborhood is its domain (`near`), and on its intersection
with the regular set both evaluations are values of the same `ArthurTerm`
(`onTrans`, `onOrig`), which agree by `ArthurTerm.eq`. Induction on the span
(`Submodule.span_induction`) extends the identity by linearity, intersecting
the neighborhoods for a sum. `LocalTransferFamily.uniform` applies this to
the compared class `π`, which lies in the span when the central character is
unitary (`decompose`), and rewrites its two evaluations at regular parameters
by the fields `endoscopic` and `ordinary` of the family. `PlaceComparison.local_eq` intersects these
neighborhoods over the finitely many places and upper Levis
(`Filter.eventually_all`); this is the second clause for one constituent.

## Splitting the endoscopic side

`PlaceCharacter.reindex` rewrites the endoscopic distribution as a sum over
the tuples `l` of local Levis whose real coefficient `δ l` is nonzero, of the
weighted sums over the translates of the slice at `l`. It exchanges the two
finite sums and groups the translates by their parent (`Finset.sum_fiberwise`);
the parent has the same bottom and upper data (`bottom`, `upper`) and hence
the same weight.

`PlaceCharacter.tensor` fixes such a tuple and a height, and assumes that at
every place the local endoscopic character equals a given linear form `I v`.
It proves, on every element of the algebraic tensor product of the local test
spaces, that the weighted sum of the stable characters of the transfers equals
`δ l` times the evaluation of the tensor product of the forms `I v`. On a
scalar multiple of a pure tensor this is the product formula of
`placeTransfer` (its third clause) after rewriting each local factor by the
assumed equality. Induction on the tensor
(`PiTensorProduct.induction_on`) extends it to sums.

`PlaceCharacter.integrate_slice` integrates this identity over the height
fibre. Convergence of each term (`Converges`) makes every summand integrable,
so the finite sum and the constant weights move inside the integral
(`MeasureTheory.integral_finsetSum`, `MeasureTheory.integral_const_mul`).
Compatibility with constant terms (`Compatible`) writes each term as the
evaluation on the transfer of the constant term at `l`, to which `tensor`
applies.

## The global identity for one constituent

`PlaceComparison.compare` proves the first clause. At a regular parameter
`z` with equality of the local rows, `semiGlobal` (its third clause, from the
recursions, integrability and the formula for `J₀`) expresses the ordinary
row `I₀ z g` on `src f` as the sum over all tuples `l` of `P.d g l` times the
integral of the local rows on the orbital constant term `T.orbital g l`. The
terms with `P.d g l = 0` vanish (`Fintype.sum_subtype_add_sum_subtype`). For
the remaining tuples, `constant` identifies `T.orbital g l (src f)` with the
constant term `D.constant l (tgt f)`, and `integrate_slice`, with the local
rows `I z v (height h v) (l v)` as the forms, identifies each term with the
corresponding term of `reindex`. The equality holds on every test `f`.

## Finite combinations and the value at zero

For finitely many constituents with unitary central characters, the
neighborhoods of `local_eq` intersect to one neighborhood of zero, on whose
regular points each constituent satisfies `compare`. Hence the two weighted
sums `E` and `I` agree there. `mem_nhds_iff` gives an open neighborhood
inside it. Since `E` and `I` agree eventually along the filter of
neighborhoods of zero within `S`, on every test their limits along that
filter coincide (`Filter.tendsto_congr'`), which is the equivalence of the
two `Extends` conditions. If zero lies in the closure of `S`, that filter is
nontrivial (`mem_closure_iff_nhdsWithin_neBot`), so limits in `ℂ` are unique
(`tendsto_nhds_unique`) and any extension of `E` equals any extension of `I`.
