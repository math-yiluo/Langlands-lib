# Reduction of the actual centralizer heights to three inputs

`CentralizerHeightStatement` (in `Langlands.Endoscopy.Weighted.CentralizerRealization`)
formalizes the height data of Waldspurger, *À propos du lemme fondamental
pondéré tordu*, Math. Ann. 343 (2009), §4.3, pp. 142–144. Take twisted
hyperspecial Levi data on \(G\), a point \(\eta\) with connected centralizer
\(D\), a model of \(D\) in good position, a Levi subgroup \(R\) of \(D\), and
compatible Levi tori \(A_{\tilde M}\) and \(A_R\) realized in one Euclidean
space. Then there are height data on \(G\) and on \(D\), linked as in
`CentralizerHeightData`, built on the given models, Levi subgroups and maps,
and with the actual pairings and unipotent subgroups. The source uses three
standard facts about reductive groups over a nonarchimedean local field
\(F\) without proof. This file states that they suffice.

## Statement

`CentralizerHeightReductionStatement.{u, v, w, w'}` is the implication

\[
\texttt{LeviCocharacterIwasawaStatement.\{u\}} \to
\texttt{TorusCentralizerModelStatement.\{u\}} \to
\texttt{SplitTorusRootNegationStatement.\{u\}} \to
\texttt{CentralizerHeightStatement.\{u, v, w, w'\}}.
\]

The three hypotheses are published statements:

- `GroupScheme.LeviCocharacterIwasawaStatement`
  (`Langlands.GroupScheme.IntegralModel.LeviCocharacterIwasawa`): for reductive
  models \(\mathcal G\) of \(G\) and \(\mathcal M\) of a subgroup \(M\) with a
  morphism of models and \(\mathcal M(\mathcal O)=M(F)\cap\mathcal G(\mathcal O)\),
  and a cocharacter \(\nu\) of \(M\) whose dynamic centralizer in \(G\) is \(M\),
  every \(g\in G(F)\) is \(u\,x\,k\) with \(u\in U_G(\nu)(F)\), \(x\in M(F)\),
  \(k\in\mathcal G(\mathcal O)\), and \(u\,x\in\mathcal G(\mathcal O)\) with
  \(u\in U_G(\nu)(F)\) forces \(x\in\mathcal M(\mathcal O)\). This is the Iwasawa
  decomposition \(G(F)=U_P(F)M(F)K\) and the decomposition
  \(K\cap P(F)=(K\cap U_P(F))(K\cap M(F))\) of the source.
- `GroupScheme.TorusCentralizerModelStatement`
  (`Langlands.GroupScheme.IntegralModel.TorusCentralizerModel`): for a reductive
  model \(\mathcal D\) of \(D\) and a maximal torus of \(D\) with a reductive model
  mapping to \(\mathcal D\), a subgroup \(R\) of \(D\) containing that torus that
  is the centralizer of a split torus has a reductive model mapping to
  \(\mathcal D\) with integral points \(R(F)\cap\mathcal D(\mathcal O)\). This
  gives the hyperspecial subgroup \(K_\eta\cap R(F)\) used on the side of \(D\).
- `GroupScheme.SplitTorusRootNegationStatement`
  (`Langlands.GroupScheme.Rational.SplitTorusRootNegationStatement`): the
  relative roots of a split torus in a connected reductive group are stable
  under negation.

The universes are those of `CentralizerHeightStatement`: `u` for the field,
`v` for the twisted space, `w` for the group `H`, and `w'` for the Euclidean
space. The three inputs concern groups over a field in universe `u`.
