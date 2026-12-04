# Ambient torus equivariance of root maps of the simply connected derived cover

`Langlands.GroupScheme.SplitPinning.derivedCoverRootEquivariance` proves
`Langlands.GroupScheme.SplitPinning.DerivedCoverRootEquivarianceStatement.{u}`.
The theorem applies over any field in universe `u` and to every homomorphism in
that statement satisfying the cover-torus conjugation law.

## Transport through the cover

Let \(T_C\) and \(T\) be the tori of the cover pinning and the ambient pinning,
respectively. The map \(f:T_C\to T\) is the isomorphism `q.torusIso` followed by
`scToTorus`. The pullback square of the preimage torus makes the two composites
\(T_C\to G\) agree. For a cover root \(\alpha_C\) and the ambient root \(\alpha\)
indexed by `q.indexEquiv a`, `q.root_eq` gives \(\alpha\circ f=\alpha_C\).
Thus applying \(C\xrightarrow{\pi}D\xrightarrow{d}G\) to the given conjugation
law for \(x\) establishes the law for its composite at every point \(f(s)\).

## Lifting simple-root values and descending the law

The proof uses the simple-root index set \(J\) of \(T_C\). The two maps from
\(\mathbb Z^J\) to the character lattices send a basis vector to the corresponding
simple root of the cover and of the ambient group. Restriction in the canonical
diagonalizable models of the tori gives maps from \(T_C\) and \(T\) to
\(D(\mathbb Z^J)\). The cover map \(\rho:T_C\to D(\mathbb Z^J)\) is flat and
surjective by `Diagonalizable.flat_and_surjective_restrictMap` because the cover
simple roots are linearly independent over \(\mathbb Z\).

Fix a test scheme \(Z\), a torus point \(t\in T(Z)\) and a global function
\(c\) on \(Z\). The proof applies
`AutomorphicAction.hom_ext_of_flat_surjective_local_lift` to the two sides of the
conjugation law. For a base change \(b:V\to Z\) with a lift \(s\in T_C(V)\) of
the simple-root coordinates of \(t\), put \(z=b^*t\,f(s)^{-1}\). Evaluating the
lift equality on each basis vector and applying `q.root_eq` shows that every
matched simple root is \(1\) at \(z\). The equivalence `q.simpleEquiv` covers
all ambient simple roots. Character evaluation is multiplicative, and
`RootPairing.Base.root_mem_span_int` puts every root in the integral span of
those simple roots. Consequently every root is \(1\) at \(z\). The theorem
`splitRootKernelCenter` makes the image of \(z\) central in \(G(V)\).

Conjugation by the image of \(z\) and scaling by \(\alpha(z)\) both act trivially.
The conjugation law holds at \(f(s)\) by transport, so multiplicativity gives the
law at \(b^*t=z f(s)\). The lemmas `VectorGroup.scalarPoint_comp` and
`VectorGroup.charValue_comp` identify this law at \(b^*c\) with the pullback of
the law at \((t,c)\). Flat-surjective descent then gives the original equality
on \(Z\).

## Sources

- Brian Conrad, *Reductive group schemes* (2014), Theorem 3.3.4 on printed
  p. 98 and the common root-kernel description in its proof on printed
  pp. 98–99 (PDF pp. 98–99). The proof uses this description through
  `splitRootKernelCenter`. Literature ID `conrad-2014-reductive-group-schemes`.
  SHA-256 `1a63a17e4ccb7e23263d65f05d93a6651262861e978e9eb0c1c53a01fd59140a`.
- James S. Milne, *Algebraic Groups* (2017), §23.a, equation (144) and
  Proposition 23.5 on printed p. 485 (PDF p. 501), with the exponent-one
  assertion for central isogenies in the proof on printed p. 486 (PDF p. 502).
  Equation (144) gives the conjugation law for root parametrizations, and
  Proposition 23.5 gives the root comparison underlying the pinning data.
  The Lean argument uses the supplied `q.root_eq` and works for any map
  satisfying the source-torus law. Literature ID `milne-2017-algebraic-groups`.
  SHA-256 `899b0f44f3c3ccfbaf5ed1cf9c180be7a8016b1c0e9709ca0c206304e5bd1cd0`.
