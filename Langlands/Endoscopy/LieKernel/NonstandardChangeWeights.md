# Joint eigenvectors of torus tangents

The module `Langlands.Endoscopy.LieKernel.NonstandardChangeWeights` records two facts about
the adjoint action of a torus on the Lie algebra of an affine group locally of finite type
over a field $k$. They are used to compare the roots of different maximal tori through
their Lie algebras.

- `exists_index_of_eigen` is pure linear algebra. Let $M=\bigoplus_\chi W_\chi$ be an
  internal direct sum of submodules. Let $a_j$ be a family of endomorphisms with
  $a_j w=d_j(\chi)w$ for $w\in W_\chi$. If $u\ne0$ satisfies $a_ju=m_ju$ for all $j$, then
  some $\chi$ with $W_\chi\ne0$ satisfies $d_j(\chi)=m_j$ for every $j$. Write
  $u=\sum_\chi u_\chi$ and choose $\chi$ with $u_\chi\neq 0$. Applying $a_j-m_j$
  componentwise gives a decomposition of $0$. By uniqueness each component
  $(d_j(\chi)-m_j)u_\chi$ vanishes.
- `bracket_of_mem_weightSpace`: let $i:T\to G$ be a homomorphism from a commutative group
  and let $w$ lie in the weight space of a character $\chi$. Then
  $[\,di(\xi),w\,]=d\chi(\xi)\,w$ for every tangent vector $\xi$ of $T$. The differential
  $d\chi(\xi)$ is the $\varepsilon$-coefficient of $\chi(\xi)$. The proof works in the
  natural finite coordinates. It combines `Lie.adjointDifferentialFamily_targetMap_of_mem_weightSpace`,
  the differential of the weight condition, with `Lie.adjointDifferentialLieHom_apply_bracket`,
  which identifies the differential of the adjoint representation with the bracket.
- `exists_weight_of_eigen`: if $T$ is a split torus, a nonzero common eigenvector of the
  vectors $di(\xi_j)$ under the bracket has a weight $\chi$ with nonzero weight space whose
  differentials are the eigenvalues. This is `exists_index_of_eigen` applied to the
  decomposition `isInternal_weightSpace_of_isSplitTorus` and to the operators
  $\operatorname{ad}\,di(\xi_j)$.

These are standard facts on weight decompositions of diagonalizable actions. See for
instance J. S. Milne, *Algebraic Groups* (2017), Chapter 12, and their use for root spaces
in J.-L. Waldspurger, *Le lemme fondamental implique le transfert* (1997), §3.2.
