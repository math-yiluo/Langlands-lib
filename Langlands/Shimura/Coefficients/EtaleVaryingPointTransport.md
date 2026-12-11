# Transport of a coefficient diagram between framed points

For \(p\colon Z\to X\), \(q\colon T\to X\), and \(g\colon T\to Z\) with \(p\circ g=q\), pullback carries sections of the inverse image along \(p\) to sections of the inverse image along \(q\). `pointSectionsPullbackAlong` applies this construction to a coefficient diagram. It uses the composition comparison for inverse image to identify the coefficients after pullback.

Suppose \(T=Z\) is a strictly henselian local spectrum and \(g\) is étale. Equip the torsor diagrams pulled back along \(p\) and \(q\) with compatible frames. At a given stage, assume the second frame projects to the projection of the first frame translated by a deck element \(a\), precomposed along \(g\) on the terminal étale chart. `pointSectionsPullbackAlong_varyingEvaluation_app` identifies the stage map, evaluated in the two frames, with the action of \(a\) on the coefficient module.

The proof commutes pullback with evaluation at the translated frame. Pullback on the sections of the constant coefficient sheaf is the identity under its constant-sheaf comparison. Diagonal invariance on the cover identifies evaluation in the translated frame with evaluation in the first frame followed by the coefficient action.
