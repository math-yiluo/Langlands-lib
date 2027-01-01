# Product coordinates for the signed Aubert degrees

`InitialComponentFacesStatement` gives a criterion for comparing the
homogeneous degrees used to compute full-group Aubert labels. It is a
derived tool for the packet comparison motivated by AGIKMS, Lemma 7.2.2
and §7.3 (arXiv:2410.13504v3, pp. 122–129).

Let $L,H$ be local groups with index-two data $D,E$ for their specified
identity subgroups. Let $C,R$ be terminal families on those subgroups and
$e:L\simeq G\times H$ a topological group isomorphism, where $G$ is
locally compact and nonarchimedean. Use an embedding $j$ of the residual
simple roots into the larger set of simple roots. A face is a set of
removed roots. The root orders need not correspond.

* `InitialComponentFaces.Shape` requires the identity subgroup of $L$ to
  correspond to $G\times H^\circ$, the second coordinate of $D.\varepsilon$
  to be $E.\varepsilon$, and $j$ to intertwine the root permutations.
  For each residual face $s$, its parabolic has compact left quotient.
  The parabolic and radical at $j(s)$ correspond to $G\times P_s$ and
  $1\times U_s$ respectively.
* `InitialComponentFaces.Off` requires that for each face outside the
  image the radical contain a subgroup corresponding to $W\times 1$,
  for some subgroup $W$ of $G$ with $A_W=0$.

Under these conditions, if the model of $\pi$ on $L$ is identified with
$e^*(A\boxtimes\tau)$ for the model of $\tau$ on $H$, the signed degree
$k$ on $\pi$ is isomorphic to $e^*(A\boxtimes\mathrm{degree}_k(\tau))$
for every $k$. This asserts degreewise isomorphisms only.
