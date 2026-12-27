# Joint expansion by finitely many detecting rows

Let $O_i$ be a family of complex distributions on a topological space $X$. For finitely many Schwartz–Bruhat tests $u_k$, `Detected.interpolate` gives indices $i_j$ and tests $v_j$ such that

$$ \theta(u_k) = \sum_j \theta(v_j) O_{i_j}(u_k) $$

for every $k$ and every distribution $\theta$ vanishing on the common kernel of the $O_i$. The index family of rows need not be finite. The interpolation list can be empty.

For each $i$ form the vector $w_i=(O_i(u_k))_k$. Choose a basis $w_{i_j}$ of the span from this family, using `exists_linearIndependent'` and `Module.Basis.span`. Extend each coordinate functional to a linear form $L_j$ on the ambient finite coordinate space. With its ordinary basis $e_k$, set $v_j=\sum_k L_j(e_k)u_k$. Then $O_i(v_j)=L_j(w_i)$. Expanding $w_i$ in the selected basis shows that $u_k-\sum_j O_{i_j}(u_k)v_j$ lies in the common kernel. Detection gives the formula.

Now assume $X,Y,Z$ are Hausdorff. For tests $f$ on $X\times Y$ and $g$ on $X\times Z$, `JointSlices.nonempty` provides one list of samples and coefficient tests such that

$$ (\theta\otimes 1)f = \sum_j \theta(v_j) (O_{i_j}\otimes 1) f, \qquad
   (\theta\otimes 1)g = \sum_j \theta(v_j) (O_{i_j}\otimes 1) g $$

for all the same detected distributions. Here $\theta\otimes 1$ denotes `Distribution.partialApplyFst`, leaving a test on the second space. Apply `SchwartzBruhat.exists_tensor_expansion` separately to $f$ and $g$, interpolate on the disjoint union of the lists of first factors, then use partial evaluation on tensors and interchange the finite sums.

For residual induction, this allows the ordinary positive constant term and a contracted twisted constant term to be sampled by identical GL orbital rows. The identities establish equality after the indicated evaluations. Any compatibility of those rows with principal matching is additional geometric information.
