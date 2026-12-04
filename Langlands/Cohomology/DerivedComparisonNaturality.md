# Naturality of the derived composite comparison

Let \(\Phi : C \to E\), \(P : E \to F\), \(T : C \to D\) and \(\Psi : D \to F\) be
additive functors between abelian categories, with \(P\) exact and \(T\)
exact and preserving injective objects. Given an isomorphism
\(e : P \circ \Phi \cong \Psi \circ T\) (in Lean `Φ ⋙ P ≅ T ⋙ Ψ`),
`DerivedComparison.rightDerivedCompIso` is the induced isomorphism
\(P \circ R^q\Phi \cong R^q\Psi \circ T\) (in Lean
`Φ.rightDerived q ⋙ P ≅ T ⋙ Ψ.rightDerived q`) in every degree \(q\).

`rightDerivedCompIso_hom_commutes` proves that this comparison is natural in
the section functors. Given a
second pair \(\Phi', \Psi'\) with its own comparison and natural transformations
\(\tau : \Phi \to \Phi'\) and \(\sigma : \Psi \to \Psi'\) forming a commutative square
with the two comparisons, that is
\(e'_X \circ P(\tau_X) = \sigma_{T X} \circ e_X\) for every \(X\), the induced maps
\(R^q\tau\) and \(R^q\sigma\) of right derived functors form a commutative square
with the two derived comparisons, in every degree \(q\).

The proof computes both derived comparisons on the chosen injective
resolution and its image under \(T\). The given square commutes term by
term on that resolution. Naturality of the homology comparison of the
exact functor \(P\) transports this equality to the homology maps.
