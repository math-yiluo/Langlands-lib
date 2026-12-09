# The Mumford map of an endomorphism graph bundle

For a homomorphism \(\lambda\colon A\to A^\vee\) and an endomorphism
\(f\) of \(A\), `graphMumfordHom` is
\(\lambda+f^\vee\circ\lambda\circ f\).
`graphMumfordHom_mumfordPresentation` proves that this is the actual Mumford
map of \(f^*L\otimes L\) when the base is a field and the supplied
normalization presents \(\lambda\) as the Mumford map of \(L\).

The proof uses the Picard class computation underlying
`MumfordPicardClass.eulerDegree`. It picks normalization and
evaluation isomorphisms for the graph bundle and checks the equality on
ordinary Picard classes, using `pointClass_injective` to recover equality
over the base. The class of a Mumford family is the pullback along addition
minus the two projection pullbacks. These three pullbacks are additive in
the line-bundle class. The class of \(f^*L\otimes L\) is the sum of those of
the two factors, and `pointClass_comp_mumford_comp_dual` identifies the
contribution of \(f^*L\) with the conjugated homomorphism.
