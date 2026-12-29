# The double cover on rational points and its torus restriction

`LabelCoverStatement` specializes Kaletha, arXiv:2209.14357v2,
Constructions 2.3.1 and 2.3.3, Lemma 2.3.2, Fact 2.3.5 and
Construction 2.3.7 (pp. 21–23) to the degree used in §3.1, (3.1.3)
and the construction on pp. 46–47. It gives the group cover and its
restriction for any pair killed by two, so it applies in particular to
the labels of `HasCommonLabel`.

Fix a connected reductive group $G$ over a locally compact, second countable
Hausdorff topological field $F$, a separable closure $K$ and a `Choice` of
maximal torus $T$ and derived cover. Assume the given torus lies in a
rational Borel (`IsAdmissibleChoice`). This implies quasi-splitness. Take
a continuous projection homomorphism from a topological group $W$ to
$\operatorname{Gal}(K/F)$, with no surjectivity requirement. For $T$ and
its preimage $T_{\mathrm{sc}}$ take `TorusInput` data, including the
ordinary correspondences and bounded cochain lifting. Require naturality
of those correspondences along $T_{\mathrm{sc}}\to T$.

`LabelCoverAt` asks for a locally compact Hausdorff presentation group,
an admissible presentation on rational points, and a torus splitting with
the corrected cocycle evaluations. Use the full family of hypercocycles
for the cocharacter map $f$ of $T_{\mathrm{sc}}\to T$. The presentation
and splitting give a single extension $E$ with central kernel the dual of
this family. The two maps into $E$ come from the simply connected derived
group and the universal cover of $T(F)$, respectively.

`HasLabelCovers` then requires the following properties for every $p=(z,c)$
with $p^2=1$.

* Pushing $E$ out by evaluation at $p$ gives a topologically exact central
  extension of $G(F)$ by $\mu_2(\mathbb C)$ with a covering projection.
  The simply connected lift is continuous and covers the derived map.
* The first coordinate satisfies $z^2=1$. The torus double cover obtained
  by evaluation at $z$ maps to the group double cover by a unique continuous
  homomorphism realizing the topological pullback and agreeing on the
  universal torus cover with the prescribed map followed by pushout.
* For any other such pair in the same `HyperClass`, there is a unique
  topological group isomorphism over $G(F)$ fixing the kernel and
  intertwining both lifts.

This formulation keeps the full dual before evaluation. The comparison
uses the trivial Weil cochain for a change by an adjoint coboundary.
The Borel pair and ordinary data remain fixed.
