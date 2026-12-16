# Constructing a homogeneous free basis

`Langlands.CommutativeAlgebra.gradedFiniteFlatFree` proves
`GradedFiniteFlatFreeStatement`. The argument uses only the given polynomial
coordinates, grading, module finiteness and flatness.

* In `exists_minimal`, homogeneous elements span by decomposition of every
  polynomial into its homogeneous components. Module finiteness yields a
  finite spanning subset, and minimizing its cardinality ensures that no
  generator is in the span of the others.
* For a homogeneous element \(q\) of degree \(j\), `component_mul` identifies
  the degree \(d\) component of \(pq\) as \(p_{d-j}q\) if \(d\ge j\), and
  zero otherwise. It suffices to check monomials and addition.
* Given a relation \(\sum_i c_i v_i=0\) among the minimal generators, fix
  \(i\) and project to the degree of \(v_i\). Closure of the subalgebra
  under homogeneous projections keeps all other terms in the span of the
  other generators. The remaining term is \(c_i(0)v_i\). Thus `rel_constant`
  proves \(c_i(0)=0\) by minimality.
* `independent` uses `Module.Flat.isTrivialRelation_of_sum_smul_eq_zero` to
  express the column of generators as \(v=ay\) with \(ca=0\) for the row
  of coefficients \(c\). Writing \(y=bv\), the matrix \(M=ab\) satisfies
  \(Mv=v\). Each row of \(M-I\) gives a relation, so \(M\) reduces to the
  identity under the given map to a field, here evaluation at the origin.
  Its determinant is therefore nonzero. As the subalgebra is a domain,
  \(cM=0\) implies \(c=0\).

The resulting basis is reindexed by a finite ordinal, preserving homogeneity.
