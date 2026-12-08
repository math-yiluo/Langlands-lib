# The finite free module at a Harris uniformizer-power stage

Let \(\mathcal O_\lambda\) be the chosen coefficient valuation ring
and suppose the rational integer \(m\) is associated to \(\pi^e\)
there, where \(\pi\) is a uniformizer and \(e>0\). Project the
Harris lattice modulo \(m^n\) to \(\mathcal O_\lambda\), then take
the cokernel of multiplication by \(\pi^n\).

Scalar extension preserves the original lattice cokernel. Since
\(\pi^n\) divides \(m^n\), the two reductions give the quotient
of the projected lattice by \(\pi^n\). The basis
`harrisLatticeBasis` extends to a basis of the projected lattice,
indexed by the dimension of the coefficient representation.
Cokernels of scalar multiplication in this basis give a product
of that many copies of \(\mathcal O_\lambda/\mathfrak m_\lambda^n\).
This is the module isomorphism `harrisUniformizerStageValueIso`.
