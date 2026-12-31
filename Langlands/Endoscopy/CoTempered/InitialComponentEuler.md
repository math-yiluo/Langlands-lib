# Euler class for an index-two Aubert complex

`InitialComponentEulerStatement` is a derived tool for the Levi comparison in the initial case of AGIKMS, arXiv:2410.13504v3, Lemma 7.2.2 and §7.3, printed pp. 122–129. The calculation takes place in the Grothendieck group of the **full** group, so it retains information distinguishing extensions of one representation of the identity subgroup.

Let $G$ be a local group with locally compact nonarchimedean identity subgroup $K$ and index-two data $D$. Take terminal data $C$ indexed by a finite linearly ordered set, Aubert models $M$, an irreducible admissible label $\pi$, a degree $m$, center ranks $Z$ and a Haar measure on $K$. Let $\chi=Z.\mathrm{correction}(D)$ have open kernel. Assume `ComponentEuler.LabelTerms` for these data. This includes exactness below $m$, vanishing above $m$, admissibility, the rank identity and both character comparisons. Assume also that every individual induction–Jacquet term for the restriction of the model of $\pi$ has finite length.

Write $X_k$ for `InitialComponent.term C π k`, the entire homogeneous degree with the signed action of the outside involution. These representations and the twist of the assigned sharp model have finite length. For every $n\ge m$ one has

$$
\sum_{k=0}^n(-1)^k[X_k]=(-1)^m[\chi\otimes M.\mathrm{sharp}(\pi)].
$$

In particular, comparisons of two such sums can use the same truncation bound even when the terminal degrees differ.
