# Negative coordinates from a positive pinning

Write $r=\operatorname{row}(a)$ and $c=\operatorname{col}(a)$ for the signed axes at a positive type D root of height one. Thus $d(c)=d(r)+1$. The permutation `switch a` exchanges $r,c$ and also their opposite axes.

`RealEllipticPinningStatement` asserts a matrix identity. Suppose $A-1$ strictly raises grade, $Q$ is monomial with permutation `switch a`, and $B=AQA$ has $B-1$ strictly lowering grade. Then
$$ B_{rc} A_{cr}=1. $$
The file uses this assertion as a hypothesis. Its origin is the rank one factorization used for the splitting invariant in Kottwitz, *Transfer factors for Lie algebras*, Lemma 4.3, specialized to the vector representation for the real comparison of Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, Appendix E.1. The column $c$ of $A$ is supported at $c$ and in grades strictly above $d(c)$. Since $d(r)\geq 0$, the mirrored interchange is confined to nonpositive grades. Consequently the only entry in column $c$ of $QA$ at grade at most $d(c)$ that can be nonzero is in row $r$. Left multiplication by $A$ copies this entry to $B_{rc}$ and multiplies it by $A_{cr}$ to give $B_{cc}=1$.

## From the rank one subgroup to the filtration

`EllipticPinning.Pinning` asks for the torus identities of the simple homomorphisms from $\mathrm{SL}_2$, membership of the upper and lower one-parameter groups in the respective radicals and the single positive matrix entry $1$ at parameter $1$ for each wall. The following deductions use the vector torus and the equivariant Lie realization of `EllipticPosition`.

* `probe` evaluates a signed doubled axis cocharacter at $2$. The resulting diagonal matrix has eigenvalue $4$ precisely on the chosen line. A scaled reflection carries these torus points according to `switch`. Comparing matrix entries forces the inverse representative to have monomial support, and invertibility makes every required entry nonzero.
* `upper_entry` scales the parameter by conjugation with the rank one diagonal. Every nonzero complex parameter has a square root and the two diagonal weights here are $1$ and $-1$. This gives the prescribed positive coordinate at every nonzero parameter.
* `opposite` verifies $x_-(1/z)=x_+(z)n(z)^{-1}x_+(z)$ by direct calculation. Applying the matrix identity to this factorization yields `lower_entry`, with the zero parameter handled by the identity matrix. The word assertion identifies simple walls with height one.
* `path` acts on the initial Lie element by the inverse of each prefix representative. `path_matrix` computes its diagonal by induction using the monomial action. `model` combines this with the transported coroot enumeration and `EllipticAxes.ev_difference` to produce `EllipticFiltration.Model`. It assumes positive strictly decreasing frequencies, the initial frequency diagonal, the lower grade bound on the section element and its prescribed negative simple entries. These results are conditional on the specified group, torus and pinning data.
