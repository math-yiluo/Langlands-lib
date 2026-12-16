# Lattice charts and pointed monodromy of the cameral torus

Ngô, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math. IHÉS
111 (2010), p. 13, (1.4.2) and §1.4.4, describes the torus of a regular
semisimple parameter and its twist by the pointed monodromy. This module
expresses the twist on the two integral lattices over a field.

## Charts at a field point

Let `J` be a `ToralTwist.CameralTorus W c` over a scheme $B$. At a field
point $b\colon\operatorname{Spec}K\to B$, fix an outer frame $s$ and a
cameral lift $x$. A `J.LatticeChart b s x` consists of linear isomorphisms
$$
  L^*\colon X\longrightarrow X^*(J_K),\qquad
  L_*\colon Y\longrightarrow X_*(J_K).
$$
The target lattices are morphisms of commutative group schemes. The
character indexed by $\chi$ acts on every $K$-test by the $\chi$ coordinate
of `J.eval` in the restricted frame and lift. Here `baseChangePointsEquiv`
views the given point on the test as a point of the original group over
$B$. The two identifications must carry the root datum pairing to the
pairing by composition into endomorphisms of the multiplicative group.

`CameralLatticeStatement` states existence of this chart for any such
`J`, $b$, $s$ and $x$ with finite root set and finite free lattices. This
is the split torus identification implicit in the pointed description,
applied when the torus with its evaluation charts is already given. It
requires neither a chosen basis nor a separably closed field.

## Transport formulas

Write $e(q)=w\,a(d)$ for `weylLift a q` at $q=(w,d)$. For a second chart
$L'$ at the frame $sd$ and lift $w^{-1}x$ in the original frame,
`LatticeChart.char_change` and `LatticeChart.cochar_change` prove
$$
  L'^*(\chi)=L^*(e(q)_X\chi),\qquad
  L'_*(\nu)=L_*(e(q)_Y\nu).
$$
Here the forward maps on $X$ and $Y$ are `weightEquiv` and
`coweightEquiv.symm`. The Weyl action on the lift commutes with restriction
by naturality of its chart and action. The formula on characters follows
on all test points from `coordinate_change`. The transpose identity for a
root datum automorphism gives preservation of the pairing with the
indicated inverse on coweights. The perfect pairing separates cocharacters,
which gives the second formula.

For $B=\operatorname{Spec}F$ and $K/F$ a field extension, let $\pi$ be a
homomorphism from $\operatorname{Aut}_F(K)$ into the semidirect product.
Assume precomposition by $\operatorname{Spec}\sigma$ on the frame and lift
is the stated right translation by $\pi(\sigma)$. Then `galois_char` and
`galois_cochar` identify the two `galoisRepresentation` actions on the
corresponding lattices with the two forward maps for $e(\pi(\sigma))$.
In particular the formulas apply over a separable closure.

For the proof, `coordinate_comp` and `coordinate_naturality` express
restriction of the evaluation coordinate. In `coordinate_descent`, the test
with structure map changed by $\operatorname{Spec}\sigma$ has the same
underlying scheme and an identity comparison over $F$. Pullback of units
by this comparison is the identity, so the new evaluation is the one in
the Galois-translated frame and lift. Applying the point formula for
Galois transport of a character now reduces the assertion to the chart
transition. Invariance of the pairing under Galois transport and the
perfect pairing argument give the cocharacter assertion.
