# A root with zero cyclic sum

`Langlands.Ngo.exists_root_sum_pow_smul_eq_zero` is an integral auxiliary
lemma for freeness of the Weyl cover. Let $P$ be a root datum with finite
root set and finite free character lattice $X$. For $w\ne1$ in its Weyl
group there exists a root $\alpha$ such that

$$
\sum_{n=0}^{\operatorname{ord}(w)-1}w^n\alpha=0.
$$

The construction uses the full character lattice. On $V=\mathbb Q\otimes X$
and its rational dual, take the images of the roots and the scalar extensions
of the coroot functionals. These embeddings are injective by freeness of $X$
and perfectness of the pairing. Evaluation recovers the integral Cartan
pairings in $\mathbb Q$. The reflection formulas on the two lattices give
the reflection permutations, and the new pairing is crystallographic.
Induction on the Weyl group lifts $w$ to an element $v$ of this rational
Weyl group whose action intertwines the embedding of $X$.

Let $N$ be the sum of the rational extensions of the powers of $w$ over the
indicated range. On embedded lattice elements it computes the integral sum
followed by rationalization. Shifting the range and using $w^{\operatorname{ord}(w)}=1$
shows that $N(w x)=N(x)$ there. If all root sums were nonzero, the finite
family of rational vectors $N(\alpha)$ would admit a functional $f$ nonzero
on every member, by `Module.exists_dual_forall_apply_ne_zero`. Then $fN$ is
regular and $v$ preserves its positive roots.
`Langlands.LinearAlgebra.weyl_eq_one_of_preserves_positive_roots` gives
$v=1$. Injectivity of rationalization and faithfulness of the weight action
would imply $w=1$, a contradiction.
