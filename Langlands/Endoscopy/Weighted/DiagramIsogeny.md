# The semisimple inverse in a twisted centralizer diagram

`DiagramIsogenyStatement` states the rational linear algebra step of
Waldspurger, *À propos du lemme fondamental pondéré tordu*, §5.3,
p. 151. The input is the table of ambient root and coroot descriptions
of `DiagramRootScale`, drawn from *L'endoscopie tordue n'est pas si
tordue*, manuscript §§3.3 and 3.6, pp. 27–28 and 33–34.

In the notation of §5.3 the two based data \(A,B\) are those of
\(M'_{\epsilon,\mathrm{SC}}\) and \(\bar H_{\mathrm{SC}}\).
`DiagramSemisimple` requires the roots and coroots to span the
respective rational spaces. Write \(e_1,e_2\) for the inclusions
on cocharacters and \(f\) for the map into the fixed torus. The map
\(\pi\) includes the identification of the quotient torus with the
endoscopic torus. The statement constructs a `Nonstandard.Isogeny`
\(\psi:A\longrightarrow B\) with

\[
  e_{1,\mathbb Q}\,\psi_*^{-1}(1\otimes y)
    = 1\otimes\pi(f(e_2(y))) \qquad (y\in Y_B).
\]

Thus \(\psi_*\) is \(j_*\) of §5.3. With \(\beta_i\) indexed by
`matchRoot` and \(k_i\) the multiplier of the integral comparison,
`IsDiagramIsogeny` also requires the two formulas

\[
  \psi_*(\alpha_i^\vee) = k_i^{-1}\beta_i^\vee,\qquad
  \psi^*(\beta_i)=k_i^{-1}\alpha_i.
\]

Indeed the integral image of \(\beta_i^\vee\) is \(k_i\alpha_i^\vee\)
in the first ambient torus. The identity \(k_j A_{ij}=k_i B_{ij}\)
of `DiagramRootScaleStatement` gives the transpose formula by evaluation
on \(\alpha_j^\vee\). These formulas specify the factors as well as
the lines in `Nonstandard.Isogeny`.

For any finite group with two based actions respecting the root
matching and its multipliers, this same isogeny admits a
`Nonstandard.CommonAction` inducing precisely those actions. The
statement concerns the semisimple summands. The construction of the
root table from the groups and the comparison on the connected centres
are separate geometric and linear algebra questions.
