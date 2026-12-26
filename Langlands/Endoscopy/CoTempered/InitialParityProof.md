# Parity of tempered blocks on one infinitesimal line

`initialParity` proves `InitialParityStatement` under the stated closure of
the field catalog. It supplies the parity implication in `InitialSupport`
for the residual comparison of AGIKMS, Lemma 7.2.2(2), pp. 122–124.

## Passing to the swapped representatives

Equality of dimension-tagged Arthur classes identifies dimensions and
gives a change of basis. It preserves triviality at a group element,
traces and signs of invariant pairings. Swapping the two special linear
groups also preserves a pairing because the conjugation data act
trivially on both factors. In a length-one tensor presentation the Arthur
action is trivial. Consequently the chosen swapped representative acts
trivially on the Deligne group. The injective zeroth column detects the
same identity on its first factor.

For each swapped representative this gives a `WeilArthurBlock`. Its
first factor has the same image on the norm graph as on the full
Weil–Deligne group, hence is irreducible there. The norm diagonal is
unchanged by the swap. Applying `initialWeights` to the two new blocks
therefore gives a common Weil class and equal parities of the two new
Arthur lengths.

## Recovering the pairing and its sign

Start with a sign \(\epsilon\) on the first original block. After the swap,
`TensorFormula.parity_first` and restriction to the Weil group give sign
\(\epsilon(-1)^{n-1}\) on its base for the new Arthur length \(n\).
Transport that pairing through the equivalence of Weil representations.

Existence of a pairing on the second original block needs a separate
argument. The transported Weil pairing gives a trace invariant under
conjugated inversion. The swapped tensor trace is the Weil trace times
the symmetric power trace. The latter is invariant under inversion by
`arthurEntry_dual_simConj`. Thus the trace of the second original block
is invariant under conjugated inversion as well. At Arthur length one,
the zeroth column is a linear equivalence from the first factor to the
whole block. Apply `ShapeParity.exists_hasParity` to the irreducible first
factor, then pull the resulting pairing back along the projection and the
inverse column equivalence.

If this sign is \(\delta\), the Weil base of the second swapped block
has sign \(\delta(-1)^{n'-1}\). Uniqueness of parity on the irreducible
base equates the two Weil signs. Multiplying by \(-1\) and using
\(n\equiv n'\pmod 2\) gives \(\epsilon=\delta\).
