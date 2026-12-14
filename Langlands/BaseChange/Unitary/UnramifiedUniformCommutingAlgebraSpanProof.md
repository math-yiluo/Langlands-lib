# Proof of the commuting algebra theorem for unitary unramified principal series

This file proves
`Langlands.BaseChange.Unitary.PrincipalSeries.UnramifiedUniformCommutingAlgebraSpan`
(see [UnramifiedUniformCommutingAlgebraSpan](UnramifiedUniformCommutingAlgebraSpan.md))
as the theorem `unramifiedUniformCommutingAlgebraSpan`: for every rational Borel model `M`
and rational root model `RM`, at a unitary unramified character \(\chi\), the uniformly
normalized self-intertwiners \(A(w)\), \(w\in W_\chi=\)`χ.stabilizer`, span the commuting
algebra \(\operatorname{End}_G I(\chi)\) over \(\mathbb C\). This is Harish-Chandra's
commuting algebra theorem in the form used by Keys, *Reducibility of unramified unitary
principal series and class-1 representations*, Math. Ann. 260 (1982), §2, printed p. 398.

## Proof

The theorem applies the reduction `unramifiedUniformCommutingAlgebraSpanReduction`
(see [UnramifiedUniformCommutingAlgebraSpanReductionProof](UnramifiedUniformCommutingAlgebraSpanReductionProof.md)),
which derives the target from four inputs, to the Library proofs of these inputs:

1. `unramifiedUniformSelfIntertwinerCocycle` proves
   `UnramifiedUniformSelfIntertwinerCocycle`: \(A(wv)=A(w)\circ A(v)\) for
   \(w,v\in W_\chi\)
   (see [UnramifiedUniformSelfIntertwinerCocycleProof](UnramifiedUniformSelfIntertwinerCocycleProof.md)).
2. `unramifiedUniformFixedVectorFourierImage` proves
   `UnramifiedUniformFixedVectorFourierImage`: on the vectors fixed by an open subgroup of
   the level, every linear operator commuting with the \(A(w)\) is the action of an element
   of \(\mathbb C[G]\)
   (see [UnramifiedUniformFixedVectorFourierImageProof](UnramifiedUniformFixedVectorFourierImageProof.md)).
3. `rationalBorelModelWeylFinite` proves `RationalBorelModelWeylFinite`: the Weyl group
   `B.W` is finite
   (see [RationalBorelModelWeylFiniteProof](RationalBorelModelWeylFiniteProof.md)).
4. `unramifiedUniformSelfIntertwinerOne` proves `UnramifiedUniformSelfIntertwinerOne`:
   \(A(1)=\mathrm{id}\)
   (see [UnramifiedUniformSelfIntertwinerOneProof](UnramifiedUniformSelfIntertwinerOneProof.md)).

By inputs 1, 3 and 4, \(\gamma\mapsto A(\gamma)\) is a representation of the finite group
\(W_\chi\) on \(I(\chi)\); the reduction combines Maschke's theorem and the Jacobson density
theorem for this representation with input 2 to show that every \(G\)-equivariant
endomorphism lies in the span of the \(A(w)\).

The proof uses only the axioms `propext`, `Classical.choice` and `Quot.sound`.
