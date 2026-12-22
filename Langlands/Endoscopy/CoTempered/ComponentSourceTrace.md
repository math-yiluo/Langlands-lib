# Detecting the sign from the old splitting

The comparison in AGIKMS, Appendix B, §B.3, starts with a splitting of
the old induction. This internal criterion for component compatibility
uses only that splitting. It applies to an additive functor \(F\) and a
`TerminalComparison` for that functor. Write \(K\) for the identity
component in the index-two description, \(T\) for the image under \(F\)
of the transported old induction and \(X\) for the desired target.

Suppose the images of the old parts are identified with the prescribed
full dual models twisted by a common quotient character \(\chi\). Assume
that the restrictions of the dual models to \(K\) are simple and pairwise
inequivalent, that \(K\) is σ-compact, and that the twisted distributions
of \(T\) and \(X\) on the outside coset satisfy `TraceAgreement` with
scalar \(\chi(\epsilon)\). This last condition includes admissibility on
\(K\). The restriction map of the comparison must have image containing
\(K\).

* `DualImages.imageSplitting` applies `dualSplitting` to the ranges of
  the original inclusions with the identity as total identification on
  \(T\). The resulting splitting of \(T\) has as parts the twisted dual
  models. The twist disappears on restriction to \(K\).
* `ComponentFamily.outside_of_source_trace` uses the inverse connected
  isomorphism and the reciprocal trace factor in `outside_of_split_trace`.
  Inverting the resulting equality recovers the prescribed factor for the
  original connected isomorphism. `DualImages.outside_of_images` applies
  this to the splitting just constructed.
* `DualImages.ofSourceTrace` removes the common twist by the inverse
  character on the entire functor. It gives the full images in the models
  for the specified dual labels. `ofSourceTrace_total` verifies pointwise
  equality with the connected comparison, and
  `fullEndomorphisms_of_source_trace` gives the operator consequence when
  the underlying object property is stable under retracts.

No splitting of \(X\) is among these inputs. In particular one can use
`dualSplitting` on the resulting images to obtain one.
