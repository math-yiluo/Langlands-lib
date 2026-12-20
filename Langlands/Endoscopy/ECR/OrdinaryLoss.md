# Ordinary symmetric Jacquet derivatives of segment products

This is the ordinary calculation underlying the support assertion before Lemma C.3.1 in Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, arXiv:2410.13504v3, p. 170. Work over the given $p$-adic field $E$, with a continuous field automorphism $\sigma$ squaring to the identity. Take an irreducible admissible test $\tau$ on $\mathrm{GL}_d(E)$, $d>0$. The hypothesis `Endpoints` realizes the last member of $\Delta$ by $\tau$ and its base by the conjugate dual of $\tau$.

`gradedOrdinary_eq_pairedLoss` identifies the ordinary symmetric Jacquet projection with the successive losses of these two endpoints on the entire graded Grothendieck group. The proof checks homogeneous inclusions. Below rank $2d$ both operators vanish. In rank $d+b+d$ the projection lands in rank $b$. For $b=0$ the comparison is `pairedLoss_terminal`, and for $b>0$ it is `pairedLoss_positive` using nested normalized Jacquet restriction. Projecting `pairedLoss_special` to each rank now gives `ordinary_specialAt`. Thus evaluation at special quotients intertwines the ordinary projection with differentiation at the last member followed by differentiation at the base.

For normalized induction of a list of segment heads, `headProductClass` packages the finite-length class. Each head is irreducible, so `hasFiniteLength_induced_of_irreducible` supplies finite length. Suppose $\Delta$ has length at least two and no segment of $a$ has the same last member as $\Delta$ or the same base as $\Delta$. Let $x$ and $y$ be such induced classes of ranks $n$ and $m$ for

$$
a+k\{\Delta\},\qquad a+k\,\mathrm{interiorOf}(\Delta)
$$

respectively. The interior removes both ends and contributes no segment for length two. `headProduct_expansion` applies `expansion_of_segment_products` using the differentiation identity just proved. Its `EndpointExpansion` gives $n=m+2dk$ and, by `EndpointExpansion.top` and `.above`, the undivided ordinary powers satisfy

$$
D^k x=(k!)^2 y,\qquad D^j x=0\quad(j>k).
$$

Each of the two sets of labelled endpoints can be removed in any order. This explains the two factorials. This calculation concerns ordinary classes only. The twisted character and stable packet comparison requires further data on extensions and transfer.
