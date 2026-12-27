# Recovering a quasi-split group from a matrix extension of the Weil group

Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, I.1.5, p. 9 and I.3.3, p. 60, use conjugation in the endoscopic
extension to prescribe a pinned action on the connected dual centralizer.
`MatrixDescentStatement` gives this construction for a general matrix
extension with a continuous homomorphic section. In the endoscopic case
the extension is the subgroup of the datum, with the connected centralizer
as its kernel.

Let $F$ have characteristic zero. Suppose the Weil projection $\rho$ to the
absolute Galois group has `FiniteWeilDescent`, meaning that every action
with finite image and open kernel factors through $\rho$ at some finite
Galois stage. Let $L\subseteq \mathrm{GL}_n(\mathbb C)\times W$ be the
matrix extension and $A$ a pinned complex group with a closed embedding
$R$ identifying its complex points with the kernel of $L\to W$.

`PinnedMatrixDescent` asserts that there are a finite Galois subextension
$K/F$ of the algebraic closure and a homomorphism $t$ from its Galois group
to automorphisms of the based root datum of $A$ satisfying both conditions
below.

* For **every** $(g,w)\in L$, the value $t(\rho(w)|_K)$ equals $a$ if and
  only if some $R(x)g$, with $x\in A(\mathbb C)$, acts by the pinned lift
  of $a$ in the representation $R$. This identifies the same value for
  all lifts of $w$, independently of the section.
* There is a quasi-split group $H/F$ with pinning data over $K$ whose
  ordinary Galois action preserves the base and the specified Lie pinning
  vectors. A pinned isomorphism identifies $A$ with its complex dual and
  intertwines the lifted action of $t$ with the dual pinned star action.
  For every choice of pinning data over the algebraic closure, such an
  isomorphism exists with the action inflated from $K$.

The assertion holds for each such $(A,R)$ with its chosen pinning. If the
kernel is Zariski closed and has no nontrivial normal subgroup consisting
of unipotent elements, the statement also gives existence of a pinned
closed realization with these properties. Connectedness of the kernel in
the classical topology is part of `MatrixLGroup`.
