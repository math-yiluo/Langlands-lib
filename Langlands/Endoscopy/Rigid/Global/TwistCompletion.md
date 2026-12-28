# Completing the isomorphism of an inner twist

Kaletha, *Global rigid inner forms and multiplicities of discrete automorphic representations*, §4.3 (pp. 64–65), uses the same geometric isomorphism $\psi$ at every place via fixed embeddings $\overline F\hookrightarrow\overline{F_v}$. This module constructs its completion and verifies the conjugation identity used there.

`TwistDiscrepancy ψ σ x` means that $\psi^{-1}\sigma(\psi)$ acts on geometric points by $g\mapsto xgx^{-1}$. For smooth source and separated target over a field, `TwistDiscrepancy.onTest` extends this equation from algebraically closed points to arbitrary tests over that geometric point. It compares two natural isomorphisms, one obtained by refining along the Galois arrow and one by precomposing with conjugation. The geometric point calculation identifies them by `localGroupIso_eq_of_isoPoints`.

`completionArrow` is the map of spectra induced by the embedding, over the global field. `completionArrow_galois` proves its decomposition square by contravariance of Spec. `completionArrow_point` identifies precomposition with the previously defined coefficient map `localizePoint` under the pullback adjunction. `completedIso` refines the original family along this arrow and base changes it to the completion.

`TwistDiscrepancy.completed` applies the test identity on the spectrum of the local algebraic closure, viewed over the global field. The decomposition square identifies the Galois arrow, and the multiplicative adjunction carries the conjugation to conjugation by the localized point. Thus the formula holds on every geometric point of the completed source, including points that need not descend to the global algebraic closure.
