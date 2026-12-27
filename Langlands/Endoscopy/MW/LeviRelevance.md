# From Levi relevance to ambient relevance

`Langlands.Endoscopy.MW.LeviRelevanceStatement` gives the relevance
implication of Mœglin and Waldspurger, *Stabilisation de la formule des
traces tordue*, vol. 1, I.3.3, p. 60, in compatible norm coordinates.
`LeviNorm.Relevant` means that `LeviNorm.D` contains a rational pair,
following I.1.8, p. 12. In particular the source of such a pair must be
strongly regular for the group in which relevance is being tested.

Let $F$ have characteristic zero. Fix a twisted Levi inclusion $j$ in a
twisted group of finite geometric outer order and a twisted inclusion $R$
on the endoscopic side. Let $n$ and $N$ be Weyl-compatible norm charts
for the Levi and ambient spaces, aligned for these inclusions. Assume
`LeviNorm.Descends n`, the Galois compatibility of the Levi diagram.
Then relevance of $n$ implies relevance of $N$.

More precisely, in each realization of the fixed split center of the
Levi one can choose a cocharacter with composite $\psi$ into the Levi
such that for **every** $(\delta,m)\in D(n)$ and for all but finitely
many $t\in F^\times$ there exists a rational endoscopic Levi point $z$
in the geometric center satisfying

$$
(z\delta,\psi(t)m)\in D(n),\qquad
(R(z\delta),j(\psi(t)m))\in D(N).
$$

This cofinite refinement uses central translation as in I.1.7, pp. 10–11.
The exceptional set may depend on the pair and can include the identity.
The implication therefore needs no assumption of ambient strong regularity
for the original point. The construction of aligned charts from dual data
is separate from this assertion.
