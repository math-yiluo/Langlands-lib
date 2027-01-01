# Transferring a twisted Levi to a quasi-split inner form

`LeviQuasiSplitTransferStatement` states the reduction in Kaletha,
*On L-embeddings and double covers of tori over local fields*, Amer. J.
Math. 148 (2026), pp. 1278–1279, Lemma 6.1.4 and its proof. It includes
existence of a quasi-split inner form of the ambient group, as in
`quasiSplitInnerFormExistence`, expressed over the chosen separable
closure $K$ of $F$. This file gives the proposition without a proof.

Use `MW.InnerGalois` for an isomorphism over $K$ that differs from each
Galois conjugate by an fppf locally inner automorphism. This formulation
allows adjoint-valued discrepancies even when a central isogeny is
inseparable. The correction to the given twist itself is required to be
conjugation by an actual $G_0(K)$-point.

For every inner twist $\xi:(G_0)_K\to G_K$ with $G_0$ quasi-split and
every twisted Levi $i:M\to G$, there are two conclusions.

* For any maximal torus $j:S\to M$, the embedding
  $\xi^{-1}\circ i_K\circ j_K$ has a conjugate defined over $F$ with
  the same domain $S$.
* For some $g\in G_0(K)$, put $\xi'=\xi\circ\operatorname{Ad}(g)$.
  There is a quasi-split twisted Levi $i_0:M_0\to G_0$ defined over $F$
  and an inner twist $\varphi:(M_0)_K\to M_K$ satisfying
  $\xi'\circ(i_0)_K=i_K\circ\varphi$. Since both vertical maps are
  isomorphisms this identifies the full inverse image. The correcting
  point may differ from the one used for the first conclusion.

The source applies Kottwitz, *Rational conjugacy classes in reductive
groups*, Duke Math. J. 49 (1982), Lemmas 3.2–3.3, pp. 789–790, to a
regular element of the connected centre. Kottwitz assumes a perfect field
in these sections (§0). The derived formulation uses the torus argument
behind Lemma 3.3 directly, as follows.

Take a quasi-split inner form $H$ of $M$ and a rational maximal torus in
a rational Borel of $H$. Map $H_K$ to $(G_0)_K$ using the inner twist to
$M_K$, the Levi inclusion and $\xi^{-1}$. Galois translates of this map
are conjugate fppf locally since both twists are inner. On the chosen
maximal torus one gets conjugacy over $K$ by smoothness of the transporter.
The rational embedding principle of `LeviTorusTransferStatement` then
allows a conjugation over $K$ making the torus embedding rational. The
same principle applied just to $S$ gives the first conclusion above.

For the corrected map from $H_K$, the conjugations comparing Galois
translates centralize the transferred maximal torus pointwise. Thus they
belong locally to that torus. They preserve the images of $H_K$ and its
Borel, and act on the former by inner automorphisms. Both images descend,
giving a quasi-split subgroup and the required inner restriction. This
argument uses no choice of a regular rational element in the centre and
explains the formulation over arbitrary fields.
