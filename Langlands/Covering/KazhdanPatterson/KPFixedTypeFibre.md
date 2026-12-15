# Finiteness for factored traces of one archimedean type

`KPFixedTypeTerm` describes a function of a family of local tests and a smooth compact kernel at infinity. It requires factorization for all such inputs. Each local factor is the distribution character of an admissible representation with a nonzero vector fixed by the specified open subgroup. The infinite factor is the trace of the integrated operator of an irreducible unitary representation unitarily equivalent to the specified one.

`finite_kpFixedTypeTerm` is a finiteness criterion for a family of these functions. Suppose the family is summable at each test, the open subgroups are compact and the specified representation at infinity is irreducible unitary. Then only finitely many indices satisfy the predicate.

The argument combines archimedean character separation with the subgroup indicator trace formula. In `kpFixedTypeTrace`, vanishing on every kernel would identify the character with an empty sum, contradicting separation. Choose a kernel giving a nonzero trace $b$. Unitary equivalence and trace class give the same trace on that kernel throughout the class. For the finite factors take indicators of the subgroups $J_p$. Their traces are the respective Haar masses times the fixed space dimensions. These dimensions are positive integers, so the norm of each qualifying term is at least
$$
|b|\prod_p \mu_p(J_p)>0.
$$
Summability implies convergence to zero along the cofinite filter, giving the result. This criterion is derived for use with factorizations of the fixed norm spectral weights.
