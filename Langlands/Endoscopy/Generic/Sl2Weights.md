# Integral weights of a triple with nilpotent raising operator

`Sl2WeightsStatement` is an auxiliary linear algebra result for the
nilpotent orbits in the scaling argument of AGIKMS (arXiv:2410.13504v3,
Appendix D.3, pp. 183–184). It supplies a grading and the behavior of the
raising maps needed to compare commutator ranks. The source of the grading
is the elementary highest weight calculation for $\mathfrak{sl}_2$.

Let $E,H,L$ be linear endomorphisms of a vector space over a field of
characteristic zero. Suppose $E$ is nilpotent and
$$[E,L]=H,\qquad [H,E]=2E,\qquad [H,L]=-2L.$$
For each integer $j$, write $W_j=\ker(H-j)$. These subspaces are
independent and span the whole space. The restriction of $E$ to $W_j$
has zero kernel for $j<0$, and $E(W_j)=W_{j+2}$ for $j\geq -1$.
In particular $E$ maps $W_{-1}$ bijectively to $W_1$.
