# Conjugating a rational centralizer to the reference torus

The geometric lift in Halleck–Dubé, [§16.1, p. 149](https://arxiv.org/pdf/2611.26750v1#page=149),
identifies the cocharacters of the regular centralizer with those of the
reference torus. This module isolates the group-scheme comparison used to
obtain such an identification. It retains the particular conjugator of the
Lie element so the resulting map of tori uses the same lift.

Let $M$ be an affine group scheme locally of finite type over $F$, and let
$K/F$ be a field extension. For $g\in M(K)$, `sectionOver` uses the
base-change equivalence of coefficient points followed by the section
equivalence to view $g$ as a section of $M_K$. For maps $j:T\to M$ and
$j_0:T_0\to M$, `ConjugatesTori K j j₀ g c` says that the isomorphism
$c:T_K\to (T_0)_K$ satisfies $j_{0,K}\circ c=\operatorname{Int}(g)\circ j_K$.
By evaluating this equality and expanding the inner automorphism,
`ConjugatesTori.apply` gives $j_{0,K}(c(t))=g_A j_K(t)g_A^{-1}$ on every
commutative $K$-algebra $A$, where $g_A$ is the constant point over $A$.

`FullToralCentralizer` requires $j_{0,K}$ to represent the full centralizer
functor of a given Lie vector. The vector is passed from the coefficient
kernel to the kernel on $M_K$ by `Lie.kernelBaseChangeEquiv`.

`ToralConjugationStatement` assumes that $j_{0,K}$ is a maximal torus and
represents the full centralizer of $\operatorname{Ad}(g)x_K$ for a rational
Lie element $x$. It asserts existence of a maximal torus in $M$ over $F$
representing the full centralizer of $x$. It also asserts that for any such
commutative representative $j$ there is a unique isomorphism $c$ satisfying
`ConjugatesTori` for this $g$. This is a descent statement. Establishing
the geometric full centralizer hypothesis from root regularity and producing
a rational representative of a regular parameter are separate steps.
