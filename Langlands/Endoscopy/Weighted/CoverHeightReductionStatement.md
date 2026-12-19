# Reduction of the actual heights on the simply connected Levi cover to two inputs

`CoverHeightStatement` (in `Langlands.Endoscopy.Weighted.SimplyConnectedLevi`)
formalizes the height data on the simply connected Levi cover in Waldspurger,
*À propos du lemme fondamental pondéré tordu*, Math. Ann. 343 (2009), §4.4,
pp. 144 and 146–147. Take the centralizer data \(P\), \(C\), \(L\) of §4.3, a
unit of \(D\) whose subgroup is the integral points \(K_\eta\) of the model of
\(D\), a face \(Q\) with its Levi subgroup \(L_Q\) and the unit of \(L_Q\) whose
subgroup is \(K_L = K_\eta\cap L_Q(F)\), the preimages \(L_{sc}\supseteq R_{sc}\)
of \(L_Q\supseteq R\) in the simply connected cover with a Euclidean realization,
and a unit of \(L_{sc}\) whose subgroup is the preimage \(K_{L_{sc}}\) of
\(K_L\). Then there are actual height data on \(L_{sc}\) with Levi subgroup
\(R_{sc}\), built on that unit. The source uses without proof that \(K_{L_{sc}}\)
is the group of integral points of a reductive model of \(L_{sc}\) in good
position with respect to \(R_{sc}\), and the Iwasawa decomposition with respect
to it. This file states that these two inputs suffice.

## Statement

`CoverHeightReductionStatement.{u, v, w, w'}` is the implication

\[
\texttt{CoverLeviModelStatement.\{u\}} \to
\texttt{LeviCocharacterIwasawaStatement.\{u\}} \to
\texttt{CoverHeightStatement.\{u, v, w, w'\}}.
\]

The two hypotheses are Library statements:

- `GroupScheme.CoverLeviModelStatement`
  (`Langlands.GroupScheme.IntegralModel.CoverLeviModel`): let \(\mathcal D\) be a
  reductive model of \(D\) and \(T\) a maximal torus of \(D\) with a reductive
  model mapping to \(\mathcal D\). Let \(L\supseteq R\supseteq T\) be subgroups of
  \(D\) that are centralizers of split tori, and \(L_{sc}\supseteq R_{sc}\) their
  preimages in the simply connected cover \(D_{sc}\to D_{der}\to D\). Then
  \(L_{sc}\) and \(R_{sc}\) have reductive models \(\mathcal L\) and
  \(\mathcal R\) with a model morphism \(\mathcal R\to\mathcal L\), such that
  \(\mathcal L(\mathcal O)\) is the preimage of \(\mathcal D(\mathcal O)\) in
  \(L_{sc}(F)\) and \(\mathcal R(\mathcal O)=R_{sc}(F)\cap\mathcal L(\mathcal O)\).
  This gives the subgroup \(K_{L_{sc}}\) of the source as the integral points of
  a reductive model, in good position with respect to \(R_{sc}\).
- `GroupScheme.LeviCocharacterIwasawaStatement`
  (`Langlands.GroupScheme.IntegralModel.LeviCocharacterIwasawa`): for reductive
  models \(\mathcal G\) of \(G\) and \(\mathcal M\) of a subgroup \(M\) with a
  morphism of models and \(\mathcal M(\mathcal O)=M(F)\cap\mathcal G(\mathcal O)\),
  and a cocharacter \(\nu\) of \(M\) whose dynamic centralizer in \(G\) is \(M\),
  every \(g\in G(F)\) is \(u\,x\,k\) with \(u\in U_G(\nu)(F)\), \(x\in M(F)\),
  \(k\in\mathcal G(\mathcal O)\), and \(u\,x\in\mathcal G(\mathcal O)\) with
  \(u\in U_G(\nu)(F)\) forces \(x\in\mathcal M(\mathcal O)\). This is the Iwasawa
  decomposition \(L_{sc}(F)=U_P(F)R_{sc}(F)K_{L_{sc}}\) and the decomposition of
  \(K_{L_{sc}}\cap P(F)\) used to define the heights on \(L_{sc}(F)\).

The universes are those of `CoverHeightStatement`: `u` for the field, `v` for
the twisted space, `w` for the group `H`, and `w'` for the Euclidean space. The
two inputs concern groups over a field in universe `u`.

## Origin

Waldspurger defines \(K_{L_{sc}}\) as the preimage in \(L_{sc}(F)\) of
\(K_L=K\cap L(F)\) (§4.4, p. 144) and uses the weights
\(v^{L_{sc}}_{R_{sc}}\) built on it (p. 147). The two inputs are the standard
facts this presupposes. The implication itself is internal to the
formalization: its proof assembles the height data from the two inputs.
