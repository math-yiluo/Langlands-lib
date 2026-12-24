# Generalized Weyl polynomials on local components and the height domain

In *A stable trace formula I. General expansions*, §1, pp. 15–16, Arthur
uses the generalized Weyl discriminant in the definition of admissibility.
For the use of admissible tests in §7, Lemma 7.2, it is useful to retain
the full polynomial
\[
   P_x(X)=\det((1+X)I-\operatorname{Ad}(x)).
\]
Its lowest nonzero coefficient gives the discriminant. The following
derived statement concerns the coefficients at **fixed** degrees.

`WeylGeometryStatement` asserts two facts.

* For a component over a characteristic-zero field, a multiplicative
  Jordan decomposition \(x=su\) gives \(P_x=P_s\). When the field is a
  topological ring, each function \(x\mapsto [X^n]P_x\) is continuous
  for the component's topology on rational points.
* For a global K-group over a number field, central torus \(Z\) and
  finite set \(S\) of places, `GlobalCentralTorus.WeylRegularity` holds.
  On the height domain the coefficients at each place, transported to
  the corresponding completion, define a continuous map into the
  product of copies of that field indexed by degree. Multiplying by a
  tuple in \(Z(F_S)\) preserves the whole tuple of polynomials.

The first assertion takes a Jordan decomposition as input. Continuity
of the lowest nonzero coefficient as its degree varies is not asserted.
