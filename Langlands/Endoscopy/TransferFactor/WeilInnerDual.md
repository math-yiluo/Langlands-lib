# Transporting the dual element on the relative quotient

This module proves `Weil.Inner.independence` for the relative factor of
Langlands–Shelstad (1987), §3.7, Theorem 3.7.A. The field is nonarchimedean of
characteristic zero. The result compares any two witnessed values for the same
matching pairs, the same fixed transfer data and the same geometric inner
twist. The twisting cochains may differ. The convention of §3.4 uses the
value of the Tate–Nakayama pairing with $s_U$ in the numerator.

The proof supplies `dual_pullback` to `independence_of_pullback` in
`WeilInnerQuotient`. Write $l,r$ and $p,p'$ for the two pairs of maps from
the simply connected preimage tori to $U,V$, and $f,g$ for the two transport
isomorphisms, so $m l=p f$ and $m r=p'g$. We show $s_U=m^*s_V$. For this
step we use the uniqueness criterion in `SUElementUniqueness`. It suffices
to compare the restrictions along $r$ and to show that $m^*s_V$ kills the
saturation of the image of $r\phi-l$, where $\phi$ is the comparison of
preimage lattices in the presentation of $s_U$.

`compare_admissible` identifies the corresponding tori inside $H$ and
compares the maps to the ordinary tori. Hence changing pinned coordinates
acts through a Weyl element of $H$. If $n$ divides all root pairings of a
pinned cocharacter $y$, `compare_pinned` and `transport_coordinate` show
that the new coordinate is $y+nd$ for $d$ in the endoscopic coroot span.
`pinned_trivial` shows $s$ kills this span. For $n=1$ the change is therefore invisible to $s$.
`surjective_pinned` supplies a pinned coordinate for each cocharacter,
and injectivity of the pinned dual torus embedding identifies the
two evaluations at that coordinate. This gives equality of the restrictions
along $r$.

For saturation it suffices to consider $n>0$ and $n\lambda=r\phi\nu-l\nu$.
On $n$-th roots of unity the two cocharacters $\nu,\phi\nu$ evaluate to the
same central point by the description of the quotient kernel. As $f,g$ and
the comparison $\phi_b$ for the second presentation are induced by conjugation,
`divisible_lift` gives $g\phi\nu-\phi_b f\nu=n\delta$ in the last preimage
lattice. Evaluation at a primitive root shows that $n$ divides all root
pairings of the common endoscopic coordinate of $\nu,\phi\nu$
(`dvd_of_central`). The changes on the two sides thus differ by $n(d'-d)$.
After cancellation the image of $\delta$ in the ordinary torus comes from
$d'-d$, so $s_V$ kills $p'\delta$. Finally

$$n(m\lambda-p'\delta)=p'\phi_b f\nu-p f\nu.$$

The defining saturation property of $s_V$ now gives $s_V(m\lambda)=1$.
The use of characteristic zero includes the roots-of-unity and conjugation
results for the simply connected cover, and the descent of $m$ in
`WeilInnerQuotient`.
