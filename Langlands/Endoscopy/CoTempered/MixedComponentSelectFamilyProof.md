# Selecting the inducing occurrence by the mixed standard quotient

`mixedComponentSelectFamily` proves `MixedComponentSelectFamilyStatement` by combining the character and Jacquet arguments of AGIKMS, [arXiv:2410.13504v3](https://arxiv.org/abs/2410.13504v3), §7.6, pp. 132–135, in case (4c) of Lemma 7.2.3. The proof uses the Library results `jacquetCriterion`, `mixedTailFamily`, `mixedCharacterFamily`, `mixedHead`, `mixedPairing` and `mixedStringFamily`, and two private lemmas of this file.

## The base occurrence and its character

Let `Z` be the Jacquet spectrum `I.T.spectrum` of the table. `jacquetCriterion`, applied with the identity `TableOcc.gen_sq` for the squares of the table generators at lengths below two and the top shortenings `I.T.top` at lengths at least two, gives the full derivative criterion `Z.system.Criterion`. On the original blocks `c.X.φ₀`, the character values `c.X.p₀` of the case agree with the corrected values `Z.system.cotValue` of the original swapped occurrence `I.swap.occ`: this is `I.swap.values` rewritten along the parameter identity `I.swap.param`.

`mixedTailFamily`, applied to the family data `I.base`, gives the even predecessor rule. `mixedCharacterFamily` then gives the vanishing of the derivative of `I.swap.occ` at length `C.d`, a tempered tail `π` and its ascent `μ` along `StarChain.ascendTail`, the identity of the parameter of `μ` with the base blocks of the mixed replacement, and the values of the generators of `μ` as the shifted values of those of `I.swap.occ`.

The tail predicate places `π` in the scope `I.base.scope`. The private lemma `scope_ascent` proves, by induction on the number of ascending derivatives, that `μ` stays in that scope: each step is a derivative at a length at least two, and the scope is closed under such derivatives. The coverage hypothesis `I.fiber` then writes `μ` as `I.E.occ j` for a packet index `j` at the base key `z`.

## The swapped and inducing members

`mixedHead` gives, for `j`, multiplicity one of the standard quotient `I.F.quotient j` in the packet at `y`, an occurrence `k'` with this label, and the pairing of `k'` as the pairing of `j` after the erasure `I.Q.erase`. `mixedPairing` transports the multiplicity along the Aubert correspondence `I.P.dual`, so the label `I.P.dual (I.F.quotient j)` has multiplicity one in the packet at `x`. The private lemma `fiber_of_once` turns multiplicity one into a nonempty fiber, which gives the occurrence `occ`.

At a retained generator `e (I.keep b)`, the erasure hypothesis `I.old` and the pairing identity reduce the sign of `k'` to the sign of `j` at `e b`. That sign is the table generator of `I.E.occ j` at the label of `b` (`TableOcc.gen_of_label`, using the label equality `I.E.reads` and the generator identity `gen_eq` of the packet family), and the character identity of `mixedCharacterFamily` turns it into the shifted value. At the mixed generator, `I.drop` sends `e I.mixed` to zero, where the additive character has value one.

## The two Jacquet words

The coefficient of the quotient label in the last induction `I.L` of `I.E.occ j` is nonzero by `I.factors`, since the quotient occurs in the standard module `I.F.standard j` with multiplicity one (`I.F.once`). The quotient is outside the coded tempered spectrum: a code equal to it would have the group of `y` as its group coordinate, where `I.tempered` gives temperedness (`MixedTable.temp`), contradicting the non-temperedness `I.F.positive` of the quotient. `mixedStringFamily` then gives the positive word with the single constituent `(C.m-1)!` times the quotient label, and the corresponding statement for every Aubert-compatible family of Jacquet operators.

For the negative word, apply the latter to the operators `I.run.N` and the permutation `I.run.U`, whose Aubert compatibility at every length at least two is `I.run.commute`. `JacquetHead.preimage` identifies the inverse image of the code of `I.swap.occ` with the inducing class `c.inducingClass`, and `I.inverse` identifies the inverse image of the quotient label with the label of `occ` in the packet at `x`.
