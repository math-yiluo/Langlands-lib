# Separating a character from a module

The intended application is to the action of the Levi center on lower
nilradical homology in the comparison of summands in Vogan, *Representations
of Real Reductive Lie Groups* (1981), Theorem 6.6.15, printed pp. 420–421.
This is an internal linear algebra criterion for constructing a central
operator that kills homology and acts as the identity at a specified
infinitesimal character.

Let $B$ be a commutative complex algebra acting by $\rho$ on $V$, and let
$\chi:B\to\mathbb C$ be a character. `Separates` asks for $z\in B$ with
$\chi(z)=1$ and $\rho(z)=0$. If the image algebra is finite dimensional,
`separates_iff` shows this is equivalent to the absence of a nonzero joint
eigenvector of character $\chi$. No finiteness on $V$ itself is needed.

Such a $z$ immediately rules out the eigenvector. Conversely, use
`exists_characterProjector_of_finiteDimensional_range` from `FiniteCenterProjector`
to take $e$ with $\chi(e)=1$ whose action has image the joint generalized
eigenspace. If $\rho(e)y$ is nonzero, evaluating the image algebra at this
vector gives a finite-dimensional nonzero invariant subspace inside that
eigenspace, by commutativity. Restrict the operators to it and apply the
common eigenvector theorem from `RootKernelEigenvector`. For every $b$ the
eigenvalue must be $\chi(b)$ by disjointness of generalized eigenspaces for
distinct eigenvalues. Thus in the absence of such a vector $e$ separates.

`finite_range` supplies the required finiteness if some module-finite map
$p:A\to B$ acts through a character of $A$. Apply the finite orbit argument
of `ZeroLeviCenterFiniteness` to left multiplication on endomorphisms, with
the identity as starting vector. Its orbit spans the image of $\rho$.
