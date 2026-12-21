# Inserting a word in the full covering kernel

`kpLabelConvolutionWord` proves `KPLabelConvolutionWordStatement`.
The argument keeps the finite tensor separate from the function on the
pure archimedean subgroup.

* Extend the finite factors to all places by auxiliary unit factors at
  infinity. The selected covariance, the unit transformation law and
  tameness give genuine local factors for the inverse character.
  `insertExtension` checks by induction that updating a finite place and
  extending commute. The update at that place is the same on both sides,
  and at all other places the factors stay fixed.
* In `insertProduct`, restrict the extended tensor to the finite subgroup
  by `finiteCoverExtension_eval`. The same evaluation applies after the
  word because `kpTraceInsertWordAt.genuine` preserves the hypotheses.
  The restricted tensor identity `kpTraceInsertWordAt.tensor` turns these
  updates into adelic insertions. Each inserting element lies in the
  finite subgroup and commutes with the pure archimedean element $g$.
  Thus each translated argument still belongs to the same coset, and
  `wordOnCoset` pulls the scalar $b(g)$ out of each integral.
* Continuity and compact support follow from the corresponding properties
  of the inserted tests and continuity of the embeddings. The central
  covariance follows from `kpTraceInsertWord.covariant`.
* `wordIntegral` inducts on the list. For each initial letter, apply
  `kpTraceInsert.integral` to the continuous compactly supported kernel
  already obtained for the remaining letters. This puts the local
  operator on the left. Applying the formula to the bounded right action
  and the full cover Haar measure yields exactly the ordered product
  `kpDiscreteWordOperator`, with the prescribed involution flags.
