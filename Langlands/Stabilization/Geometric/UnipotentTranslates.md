# Central translates of the unipotent forms

The source is James Arthur, *A stable trace formula III. Proof of the main
theorems* (`arthur-stable-trace-formula-III`), §2, p. 16, the paragraph
before Lemma 2.1.

For a test \(f\) on \(G_V\) and a rational central element \(z\) that is
bounded outside \(V\), Arthur sets \(f_z(x)=f(zx)\) and
\[
I_{z,\rm unip}(f,S)=I_{\rm unip}(f_z,S),
\]
with the same definition for the endoscopic form \(I^{\mathcal E}_{\rm unip}\)
and the stable form \(S^G_{\rm unip}\). He lets \(z\) range over the group
\(Z(G)^-_{V,o}=Z(G)_{V,o}Z_V/Z_V\).

The objects used are the following. The unipotent forms
`Indexed.unipotentForm`, `Indexed.endoscopicUnipotentForm` and
`Indexed.stableUnipotentForm` (Arthur's (2.1)–(2.3)) are in
`Langlands.Stabilization.Geometric.UnipotentCoefficients`. The index group
`GlobalCentre.BoundedQuotient` (Arthur's \(Z(G)^-_{V,o}\)) and the translate
`GlobalCentre.classTranslate` on the test space are in
`Langlands.Stabilization.Geometric.CentralTranslates`, and the condition
`GlobalCentre.TranslationInvariant` that the test space is stable under the
translates is in `Langlands.Stabilization.Geometric.KGroupCentreHeight`.

## Definitions

Let `Q : GlobalCentre G` be the centre, `hT` the condition that the test
space `TV.space` is stable under the translates, and
`z : Q.BoundedQuotient Z V`.

- `Indexed.translateUnipotentForm I C Q hT u z f` is
  \(I_{z,\rm unip}(f,S)=I_{\rm unip}(f_z,S)\).
- `Indexed.translateEndoscopicUnipotentForm I C Q hT CV u z f` is
  \(I^{\mathcal E}_{z,\rm unip}(f,S)=I^{\mathcal E}_{\rm unip}(f_z,S)\).
- `Indexed.translateStableUnipotentForm I C Q hT CV h u z f` is
  \(S^G_{z,\rm unip}(f,S)=S^G_{\rm unip}(f_z,S)\), for quasisplit \(G\).

Here \(f_z\) is `Q.classTranslate TV hT z f`, the translate by the chosen
representative `Quotient.out z` of the class \(z\). By
`GlobalCentre.classTranslate_mk`, when the central character satisfies
`GlobalCentre.TrivialOnTorusKernel` the translate does not depend on that
choice, which is how Arthur's definition on the quotient is meant.
