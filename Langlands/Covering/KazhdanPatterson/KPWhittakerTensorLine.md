# A common form from one-dimensional spaces of partial evaluations

The factorization in Kazhdan and Patterson, *Metaplectic forms*, p. 126,
motivates the following finite tensor product argument. The module proves it
directly for algebraic linear forms, with no finite dimension hypothesis on
the factors.

## Tensor products

In `exists_dual_of_rank_le_one_slices` let $W_i\subseteq V_i^*$ have rank
at most one for each index in a finite set. Consider all forms on the tensor
product whose partial evaluations in slot $i$ belong to $W_i$ for every
choice of the other entries. If all these forms vanish, choose the zero form.
Otherwise choose one such $L$ nonzero on a pure tensor $\otimes y_i$.
For any other such $M$, put

$$ a=M(\otimes y_i)/L(\otimes y_i),\qquad N=M-aL. $$

Then $N$ has the same partial evaluation property and vanishes at $\otimes y_i$.
For $f,g\in W_i$ the identity $f(x)g(y)=f(y)g(x)$ follows by expressing
both as multiples of one generator. Apply it to the partial evaluation of
$N$ at a tuple $z$ and of $L$ at the original tuple $y$. This expresses
$N(\otimes z_j)L(\otimes y_j)$ as a product with a factor given by $N$
at the tuple obtained by restoring $z_i$ to $y_i$. Induction on the set of
entries allowed to differ gives vanishing on all pure tensors, hence $N=0$.
The argument includes the empty index set.

## Whittaker coefficients

`exists_dual_kpRealizationTensorSpace_of_local_bounds` uses the spaces of
local Whittaker functionals for the fixed local realizations and characters
as $W_i$. For a joint intertwiner $T$ into continuous rationally invariant
functions and an evaluation point $e$ with identity projected coordinates at
the specified places, $y\mapsto W_\Psi(Ty)(e)$ is linear by additivity and
homogeneity of the coefficient. The transformation law
`borelWhittakerCoefficient_kpRealizationTensorRep` puts every partial
evaluation in the appropriate $W_i$ via `comp_tprod_mem_kpWhittakerFunctionals`.
Under the local rank bounds, the preceding argument gives a single $L$ for
all these pairs $(T,e)$.
