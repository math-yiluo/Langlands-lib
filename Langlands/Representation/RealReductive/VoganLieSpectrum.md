# Central characters detected by scalar covariants

For a representation $\tau$ of $Q$, `centralSpace` is the joint eigenspace
of the center $Z$ of $U(Q)$ for a function $c:Z\to\mathbb C$. Allowing all
functions keeps the indexing independent of $\tau$. Only a function with a
nonzero joint eigenspace contributes to the spectrum.

Suppose $j:Q\to L$ is an injection of finite dimensional complex Lie algebras,
$A\subseteq j(Q)$ is a Lie subalgebra, and the restriction of $V$ to $Q$ is
spanned by joint eigenvectors. For a free resolution $C$ of $V$, if the
scalar $(A,\chi)$-covariants on $C$ are not acyclic, then some $c$ with
nonzero `centralSpace` vanishes on every central element killed by all
$(A,\chi)$-covariant functionals on $U(Q)$, using $j$ to pull back the condition.
This is `centralSpace_of_not_acyclic`.

The proof derives this criterion from `acyclic_of_center`. First the joint
eigenspaces are independent by Mathlib's independence theorem for simultaneous
generalized eigenspaces of commuting operators. They are invariant under $Q$
by centrality. The spanning hypothesis gives an internal direct sum, and its
coordinate map sends a vector in the $c$-summand to the finitely supported
family with that vector at $c$. By induction on finite sums this map is
equivariant and is a section of `centralSum` whenever $z_c$ acts as the
identity on its summand. If the conclusion fails, on each nonzero summand
choose a central element killed by the functionals with nonzero eigenvalue
and scale by its inverse eigenvalue. Choose zero on the zero summands.
These operators and the section give acyclicity, a contradiction.
