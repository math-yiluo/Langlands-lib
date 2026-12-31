# Inducing a local expression for a two-cocycle on a lattice

This is the evaluation form of the calculation in `TateSection`, with a projection $P$ commuting with the action of the subgroup $D$. For a chosen section $r$ of $G/D$ write $u(g,w)=r(w)^{-1}gr(g^{-1}w)$. The translated projection $P_w=r(w)Pr(w)^{-1}$ satisfies $P_w g=gP_{g^{-1}w}$.

Suppose that on $D$, the projection of $z$ is the sum of a cocycle $k$ multiplied by a linear form $l$ and the differential of $b$. The theorem `induce` expresses $P_w z(g,h)$ using $r(w)k(u(g,w),u(h,g^{-1}w))$ multiplied by $l(r(w)^{-1}x)$. Its remaining term is the differential with permutation of the coordinates of the cochain

$$P_w\big(z(g,r(g^{-1}w))-z(r(w),u(g,w))\big)+r(w)b(u(g,w)).$$

Here the action on a homomorphism includes inverse translation of the input. The proof first expands three cocycle identities to compare the original cocycle with the induction of its restriction. Applying $P_w$ and expanding the local equation yields the formula. Invariance of $l$ under $D$ gives equivariance of the translated weights by the defining relation of $u$.
