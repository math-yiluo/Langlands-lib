# Standard target refinements on rational points

In `ComponentEuler.FixedWeyl.Rational`, let \(I,J\) be the retained
roots of the target and source, respectively. Let \(w\) be minimal for
\(W_J\backslash W/W_I\), and let \(n\) be any lift of \(w^{-1}\).
Write \(S_w(A)\) for `simpleImage`, the simple reflections obtained
by conjugating the reflections indexed by \(A\) by \(w\).
The source index used for cancellation is \(B=S_w(I)\cap J\).
`image_back` shows that
\[
  S_{w^{-1}}(B)=S_{w^{-1}}(J)\cap I=:K.
\]
This follows by reversing the conjugation and using injectivity of the
simple reflection labels. In particular the target refinement is determined
by \(w,B\), even when \(I\) varies.

`target` proves the `Target` conditions. We have \(K\subseteq I\),
\(M_K\le M_I\), and, within \(M_I\), the parabolic and radical for
\(K\) coincide with the restrictions of \(nP_Jn^{-1}\) and
\(nU_Jn^{-1}\). The proof uses the canonical root comparisons to obtain
the rational source intersection identities, then applies the target
form at the inverse minimum. Finally \(P_I\cap nP_Jn^{-1}\le P_K\).
Indeed projection onto \(M_I\) preserves the conjugated parabolic,
so the projected factor lies in \(P_K\). The remaining factor is in
\(U_I\le U_K\).

These calculations supply the standard subgroup geometry for repeated
cells in the internal comparison of AGIKMS Theorem B.2.3(5) with
§§B.4–B.5 for Proposition B.3.2(2a).
