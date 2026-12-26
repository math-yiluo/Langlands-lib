# Compatible Galois transport for a matching pair: proof

The theorem `Langlands.Endoscopy.Weighted.diagramMatchingTransport` proves
`DiagramMatchingTransportStatement` (module
`Langlands.Endoscopy.Weighted.DiagramMatchingTransport`). For a regular
geometric pair \((\gamma,\delta)\) with transporters \(g\) and \(h\), it gives a
point \(c\) of the simply connected cover \(D.C\) such that
`D.CompatibleTransport c g h` holds.

The proof is one application of
`diagramMatchingTransport_of_inputs` (module
`Langlands.Endoscopy.Weighted.DiagramMatchingTransportReduction`). That theorem
derives the statement from two inputs:

- `diagramRegularWeyl` (module
  `Langlands.Endoscopy.Weighted.DiagramRegularWeylProof`), which proves
  `DiagramRegularWeylStatement`. It is used here at the universe of the base
  field, `Type`.
- `diagramWeylRealization` (module
  `Langlands.Endoscopy.Weighted.DiagramWeylRealizationProof`), which proves
  `DiagramWeylRealizationStatement`.

The mathematical argument is the group-theoretic core
`matchingTransport_core` (module
`Langlands.Endoscopy.Weighted.DiagramMatchingTransportCore`). The transporter
\(g\,\sigma(g)^{-1}\) acts on the reference torus by a fixed-group Weyl element
\(w_\sigma\), by regular Weyl transport. Normalizers in the cover realizing the
\(w_\sigma\) form a locally constant cocycle modulo the torus \(R\). Realization
writes that cocycle as \(c\,\sigma(c)^{-1}\) modulo \(R\). On the endoscopic
side, the set of \(\sigma\) for which \(h\,\sigma(h)^{-1}\) induces the same
action through \(q\) is a closed subgroup. It contains the inertia subgroup and
the Frobenius, by the Weyl comparison data of the diagram, so it is the whole
Galois group. The reduction module supplies the scheme-theoretic hypotheses of
the core for a reference diagram. Its Markdown page lists them.
