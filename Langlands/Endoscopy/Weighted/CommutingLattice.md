# Integral conjugates of commuting perturbations

Let \(G\) be a smooth connected affine group over a nonarchimedean local
field \(F\), with a smooth integral model \(M\). Let \(x\) have a torus
as its full centralizer in the sense of `ToralCentralizer`.
Then `RationalLie.eventually_conjugate_mem_lattice_iff` gives a neighborhood
of \(x\) in the rational Lie algebra such that every \(y\) in this
neighborhood commuting with \(x\) satisfies
\[
  \operatorname{Ad}(g)x\in\operatorname{Lie}(M)(\mathcal O_F)
  \quad\Longleftrightarrow\quad
  \operatorname{Ad}(g)y\in\operatorname{Lie}(M)(\mathcal O_F)
  \qquad (g\in G(F)).
\]
The neighborhood works for all \(g\) at once over this fixed field.

This is a local constancy argument for the unit function in Lie orbital
integrals. The invariant `tangentCoefficients` of a matrix representation
records all characteristic coefficients of its differential. They are
continuous by linearity and polynomial dependence, and invariant under
conjugation by equivariance of the differential.

The proof applies the compact shell argument of `CommutingPerturbation`
to the product of these invariants for the adjoint representation and a
representation with injective differential. The lattice is compact open
by smoothness of the model. A lattice basis identifies the Lie algebra
with a finite product of copies of the field, and the bracket is continuous
by bilinearity. The separation hypothesis follows from `commuting_zero`
in `CommutingToral` over an algebraic closure, using the first invariant
at \(x\) and the second at zero.
