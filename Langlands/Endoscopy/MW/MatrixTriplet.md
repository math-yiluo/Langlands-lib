# Matrix coordinates for a triplet

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
I.1.4–5, pp. 7–9, uses a pinned Weil action, a dual twist fixing the Weil
section and a twisted dual coset in the definition of endoscopic data.
`MatrixTripletStatement` is a realization of these ingredients in the coordinates
of `Data.TwistedMatrixLGroup`. The choice of representation is auxiliary.

Let $d$ specify geometric pinning data over an algebraic closure of a field
$F$ of characteristic zero. Let $W$ be a topological group mapping continuously
by $\rho$ to the absolute Galois group. For every `Triplet d ρ` the statement
asserts the existence of a `MatrixChart d ρ T.θ`. It consists of a matrix
L-group with twist $t$, a closed embedding $R$ of the complex dual group
into $\mathrm{GL}_n$ faithful on points, and a continuous homomorphism
$\sigma:W\to\mathrm{GL}_n(\mathbb C)$. Conjugation by $\sigma(w)$ on the
image implements the pinned Weil action. Conjugation by $t$ implements the
dual twist. The matrix $t$ has finite order and commutes with every $\sigma(w)$.
The class $\mathbf a$ places no restriction on the representation.

The matrix group consists exactly of pairs $(g,w)$ with
$g\sigma(w)^{-1}\in R(\widehat G)$. It is closed in the product topology.
Its kernel over $W$ is $R(\widehat G)$, connected and algebraic in the sense of
`Generic.MatrixLGroup.Algebraic`. Every normal subgroup of this kernel consisting
of unipotent matrices is trivial. The statement makes no choice of Hermitian
form and asserts no stability under conjugate transpose.

The group isomorphism from the semidirect product sends $(x,w)$ to
$(R(x)\sigma(w),w)$. Together with the conjugation identities this specifies
the twisted dual coset by $x\mapsto R(x)t$ and fixes the Weil section.
