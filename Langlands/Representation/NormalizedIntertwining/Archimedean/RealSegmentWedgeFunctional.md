# Translating an upper triangular eigenfunctional

`HighestStep.realSegmentWedgeFunctional` starts with a matrix unit action on a complex vector space $W$ and a nonzero linear functional $p$ that kills strictly upper triangular images and satisfies $p(E_{ii}w)=\beta_i p(w)$. The diagonal entries $\beta_i$ are the actual eigenvalues, so the normalization by half the sum of positive roots, if used, must already be included.

Let $S$ be enumerated in strictly decreasing order by $f$ from `Fin r`. Assume `Admissible (-β) f` as in `RealSegmentHighestWedge`. Tensor $W$ with the dual of $\bigwedge^r\mathbb C^n$, allowing an additional infinitesimal twist by $c$ times the trace. Then such a functional exists on the tensor product with eigenvalues

$$
\beta_i-\mathbf{1}_S(i)+c.
$$

In particular $c=0$ lowers the selected coordinates and $c=1$ raises their complement. This is an infinitesimal statement. It imposes no sign character on the functional.

The result is derived by applying `realSegmentHighestWedge` to the contragredient action on the full linear dual of $W$. The starting weight there is $-\beta$. Writing $V$ for the exterior power, the proof pairs $W^*\otimes V$ with $W\otimes V^*$ by evaluation on each factor. This realizes the required dual action by the tensor action on the first space. No nonzero tensor on the first side pairs to zero with the whole second side. Indeed, `dualTensorHom_bijective_of_finite_projective_right` identifies the first side with maps from $W$ to $V$ since $V$ is finite dimensional, and linear functionals separate points of $V$. Finally the trace term adds $c$ at each diagonal coordinate and leaves strictly upper triangular operators unchanged.
