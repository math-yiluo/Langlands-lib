# Extending the section comparison over the whole action space

Let an affine group scheme \(G/S\) act on a separated \(S\)-scheme
\(Z\) with invariant \(\chi:Z\to C\) and section \(\epsilon\). Write
\(I\) for the universal stabilizer on \(Z\) and \(J=\epsilon^* I\).

`IsSectionExtension` specifies a homomorphism \(\chi^*J\to I\) by
its restriction to an open \(U\) of \(Z\). After the canonical
identification of iterated pullbacks, that restriction must be an
isomorphism induced by conjugation by every transporter from the
section to the tautological point.

`SectionStabilizerExtensionStatement` assumes the following conditions.

* \(Z\) is affine, integral and locally noetherian with integrally closed
  coordinate ring. At each point outside \(U\) its stalk has Krull
  dimension at least two.
* The orbit of \(\epsilon\) factors through a smooth surjective
  quasi-compact map \(G\times_S C\to U\).
* \(J\) becomes commutative after a quasi-compact schematically dominant
  base change.

There is then a unique homomorphism satisfying `IsSectionExtension`.
This is the group action argument for the extension in Ngô, *Le lemme
fondamental pour les algèbres de Lie*, §2.1, Lemma 2.1.1, p. 30.
For the split adjoint action the open is the regular locus. The
geometric hypotheses above remain to be checked in any application.
