# Proof of the residue inflation comparison

`Langlands.Stabilization.Conventions.residueInflation` proves
`ResidueInflationStatement`. For any continuous homomorphism
$\pi\colon W\to\Gamma$, the dual group of `residuePullback π L` consists
of the matrices $g$ with $(g,\pi(1))\in L$. Since $\pi(1)=1$, the dual
group and its centre are unchanged. For $(g,w)$ in the pullback,
`inflate_cocycle` applies the cocycle equation for $b$ at $(g,\pi(w))$
and $\pi(w')$ to get the equation for $b\circ\pi$ at $(g,w)$ and $w'$.
Continuity follows by composition. The central element $1$ witnesses
that this cocycle is cohomologous to itself, so it lies in the image.
The same substitution $(g,w)\mapsto(g,\pi(w))$ preserves any witness
to `Cohomologous` over $\Gamma$.

For a central $z$, write $d_z(g)=z g z^{-1}g^{-1}$. Conjugation by
$(g,w)$ preserves the dual group, so $d_z(g)$ lies in the dual group and
commutes with any other central $y$. This proves
$d_z(g)d_y(g)=d_{yz}(g)$. Taking $y=z^{-1}$ also gives the inverse.
The proof thus composes and reverses changes of representative, yielding
the claimed invariance of membership in the image.

For $\pi=$ `weilResidue F`, the trivial cocycle inflates from the
trivial one. If $w$ lies in inertia, its integer degree is zero. The
pullback defining the Weil group then gives trivial profinite degree,
so the finite-field Galois equivalence gives $\pi(w)=1$. Thus $(1,w)$
belongs to the pulled-back L-group. At this pair the coboundary is
$d_z(1)=1$, so every representative $a$ cohomologous to $b\circ\pi$
satisfies $a(w)=b(1)$. Evaluating the cocycle equation at the identity
gives $b(1)=b(1)^2$, hence $a(w)=1$. This proves triviality on inertia
for every unramified representative. The converse is outside the statement.

The normalization is that of C. Mœglin and J.-L. Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1 (2016), I.1.5,
printed pp. 8–9, and I.6.1 (3), printed p. 156.
`moeglin-waldspurger-2016-twisted-stabilization-1`, SHA-256
`2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`.
