# Logarithms in an arbitrary compact matching frame

Waldspurger, *À propos du lemme fondamental pondéré tordu*, §5.1, p. 147, separates the unipotent and prime-to-residue-characteristic factors of a compact target. Section 5.3, p. 151, uses the inverse of the map from the connected fixed torus to the quotient on Lie algebras. This module implements the torus calculation in any frame joining the original pair. It requires no integral position for the frame.

Write \(q:W\to U\) for the composite of the inclusion of the connected fixed torus with the quotient. For a positive period \(n\) prime to the residue characteristic, the norm gives \(r:U\to W\) with \(q\circ r=[n]\). The direction in `DiagramNormInverse.lift_exponential` is
\[
  Y\in\operatorname{Lie}(U)(F)
  \longmapsto jY=(dq)^{-1}Y=dr(n^{-1}Y)\in\operatorname{Lie}(W)(F).
\]
Division by \(n\) preserves topological nilpotence. Exponentiate \(n^{-1}Y\) on \(U\) and apply \(r\) to obtain \(a\). Naturality gives an exponential of \(jY\). Applying \(q\) and using uniqueness on \(U\) proves \(q(a)=\exp(Y)\).

For `DiagramFrame.exists_logarithm`, removal in the original frame shows that the unipotent factor lies in the image of the endoscopic torus. Closedness and Galois descent recover its topologically unipotent rational point. The group bound on the endoscopic group passes to its closed torus. The local exponential theorem gives \(Y\), and restriction of the pinned twist supplies a suitable period for the norm. `DiagramFrame.Logarithm` records the two exponential pairs and the projection equation.

`Logarithm.unique` identifies the endoscopic rational points by injectivity of the torus inclusion and extension of scalars. Logarithm uniqueness then identifies \(Y\). Both inverse differentials have the same inverse \(dq\), even when their chosen periods differ. This proves uniqueness of the two Lie coordinates within the frame.
