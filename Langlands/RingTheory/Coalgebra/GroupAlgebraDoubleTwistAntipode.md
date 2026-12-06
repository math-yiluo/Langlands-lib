# The antipode axioms of the central double twist

`Langlands.RingTheory.GroupAlgebraComodule.doubleTwistAntipodeStatement` proves exactly the
proposition `Langlands.RingTheory.GroupAlgebraComodule.DoubleTwistAntipodeStatement.{u,v,w,x}`
from `Langlands.RingTheory.Coalgebra.GroupAlgebraDoubleTwist`. The four universes are
arbitrary and independent. The proof uses only the axioms `propext`,
`Classical.choice` and `Quot.sound`.

Let \(R\) be a commutative ring, \(M\) an additive commutative group, \(H\) a
commutative \(R\)-Hopf algebra, \(E\) a finite group with decidable equality,
\(r : H \to R[M]\) a bialgebra homomorphism with `IsCentral r`, and `D` a
`DoubleTwistDatum R M E`, that is, functions \(\sigma_m(e_1, e_2)\) and \(\tau_e(a, b)\) with
values in \(R^\times\) satisfying the conditions of that structure. The map

\[
S(F)(e) = \sum_m \kappa_m(e)\, S_H\bigl(F(e^{-1})_m\bigr), \qquad
\kappa_m(e) = \bigl(\sigma_m(e^{-1}, e)\, \tau_e(-m, m)\bigr)^{-1}
\]

(`doubleTwistAntipode r D`, with \(\kappa\) = `DoubleTwistDatum.antipodeScalar`) satisfies
the equations in `IsDoubleTwistAntipode r D`. These are
\(m (S \otimes \mathrm{id}) \Delta = \eta \varepsilon\) and
\(m (\mathrm{id} \otimes S) \Delta = \eta \varepsilon\) for the twisted product \(m\), the twisted
comultiplication `doubleTwistComul r D` and the counit `doubleTwistCounit r D` of
`DoubleTwist r D`, the functions \(E \to H\). Here \(x_m\) is the weight-\(m\) component of
\(x \in H\) for the coaction \((r \otimes \mathrm{id})\Delta_H\), and \(H_m\) is the
submodule of elements of weight \(m\).

## Idea of the proof

For \(z\) of weight \(a\), the twisted product of
`Langlands.RingTheory.Coalgebra.GroupAlgebraCocycleTwist` satisfies

\[
w \star_\tau z = \sum_b \tau(b - a, a)\, (w z)_b.
\]

The formula expresses the twisted product with a homogeneous element as the untwisted product
followed by a rescaling of the weight components. For \(x \in H_a\), centrality of \(r\)
puts \(\Delta_H x\) in the image of the projection onto weight \(a\) in both tensor factors.
Applying the formula to the antipode law
\(\sum S_H(x') x'' = \varepsilon_H(x) 1\) of \(H\), whose right-hand side has weight \(0\),
gives \(\sum S_H(x') \star_\tau x'' = \tau(-a, a)\, \varepsilon_H(x) 1\). The other law gives
\(\sum x' \star_\tau S_H(x'') = \tau(a, -a)\, \varepsilon_H(x) 1\).

On \(\iota_e x\) with \(x \in H_a\) (\(\iota_e\) puts an element in the fibre over \(e\)),
\(m (S \otimes \mathrm{id}) \Delta (\iota_e x)\) is a sum over \(e_1\) of products of an
element of the fibre over \(e_1^{-1}\) with one of the fibre over \(e_1^{-1} e\). It vanishes
unless \(e = 1\), as does \(\varepsilon(\iota_e x)\). For \(e = 1\) the summand for \(e_1\) is
\(\sigma_a(e_1, e_1^{-1})\, \kappa_a(e_1^{-1})\, \tau_{e_1^{-1}}(-a, a)\, \varepsilon_H(x)\)
times \(\iota_{e_1^{-1}}(1)\), and the choice of \(\kappa\) makes the scalar
\(\varepsilon_H(x)\). Summing \(\iota_f(1)\) over all \(f\) gives the unit. The second axiom
is the same computation, with the summand for \(e_1\) equal to
\(\sigma_a(e_1, e_1^{-1})\, \kappa_a(e_1)\, \tau_{e_1}(a, -a)\, \varepsilon_H(x)\) times
\(\iota_{e_1}(1)\). The symmetry of \(\tau_{e_1}\) and
\(\sigma_a(e_1, e_1^{-1}) = \sigma_a(e_1^{-1}, e_1)\) make the scalar
\(\varepsilon_H(x)\).

## Lemmas, in file order

### Weight rescaling and twisted products

- `weightScale_comp_weightProj` identifies rescaling by \(c : M \to R\) after projection
  to weight \(a\) with multiplication by \(c(a)\) on that weight component.
- `twistMul_eq_weightScale_mul_of_mem_right` computes \(w \star_\sigma z\) for \(z\) of
  weight \(a\) by rescaling \(w z\) with \(b \mapsto \sigma(b - a, a)\). The proof inducts
  over weight decompositions of \(w\) (`induction_on_weights`) and uses `twistMul_of_mem`
  on homogeneous pairs.
- `twistMul_eq_weightScale_mul_of_mem_left` computes \(y \star_\sigma w\) for \(y\) of
  weight \(a\) by rescaling \(y w\) with \(b \mapsto \sigma(a, b - a)\).
- `lift_twistMul_map_weightProj_right` and `lift_twistMul_map_weightProj_left` extend
  these formulas to tensors \((f \otimes P_a)(t)\) and \((P_a \otimes f)(t)\), respectively.
  Here \(P_a\) projects to weight \(a\). The proofs use induction on tensors for the product
  `TensorProduct.lift (twistMul ζ σ)`, where \(\zeta\) is the algebra coaction.

### The Hopf algebra \(H\) with the coaction `coaction r`

- `rTensor_weightProj_comul_self` proves that for \(x \in H_a\), \((P_a \otimes \mathrm{id}) \Delta_H x
  = \Delta_H x\) (from `rTensor_weightProj_comul`).
- `lTensor_weightProj_comul_self` proves that for central \(r\) and \(x \in H_a\),
  \((\mathrm{id} \otimes P_a) \Delta_H x = \Delta_H x\) (from `lTensor_weightProj_comul`).
- `rTensor_weightScale_comul` and `lTensor_weightScale_comul` show that rescaling a tensor
  factor of \(\Delta_H x\) by \(c\) multiplies the tensor by \(c(a)\). The second requires centrality.
- `lift_twistMul_rTensor_antipode_comul` shows that for central \(r\) and \(x \in H_a\),
  \(\sum S_H(c \cdot x') \star_\tau x'' = c(a)\, \varepsilon_H(x)\, \tau(-a, a)\, 1\), where
  \(c \cdot\) is `weightScale` by \(c\). It combines the lemmas above with
  `HopfAlgebra.mul_antipode_rTensor_comul_apply` and the fact that \(1\) has weight \(0\).
- `lift_twistMul_lTensor_antipode_comul` proves
  \(\sum x' \star_\tau S_H(c \cdot x'') = c(a)\, \varepsilon_H(x)\, \tau(a, -a)\, 1\) using
  `HopfAlgebra.mul_antipode_lTensor_comul_apply`.

### Scalar identities

- `DoubleTwistDatum.σ_inv_comm` proves \(\sigma_m(e, e^{-1}) = \sigma_m(e^{-1}, e)\) from
  `σ_cocycle` at \((e, e^{-1}, e)\) and the normalizations `σ_one_left` and `σ_one_right`.
- `units_mul_inv_mul_mul` cancels the twist coefficients via
  \(s\, ((s t)^{-1} (c\, t)) = c\) for units \(s, t\) of \(R\) and \(c \in R\).

### The double twist for finite \(E\) with decidable equality

- `doubleTwistAntipode_ofFibre` computes \(S(\iota_e y) = \iota_{e^{-1}}\bigl(S_H(\kappa(e^{-1})
  \cdot y)\bigr)\), with \(\kappa(e^{-1}) \cdot\) the rescaling by
  \(m \mapsto \kappa_m(e^{-1})\).
- `mul'_rTensor_antipode_map_ofFibre` evaluates \(m (S \otimes \mathrm{id})\) on
  \((\iota_f \otimes \iota_g)(t)\) by tensor induction and the lemmas
  `ofFibre_mul_ofFibre_same` and `ofFibre_mul_ofFibre_of_ne`. If \(f^{-1} = g\), the result is
  \(\iota_g\) of the \(\tau_g\)-twisted product of
  \((S_H \circ (\kappa(g) \cdot) \otimes \mathrm{id})(t)\). For \(f^{-1} \ne g\), the product vanishes.
- `mul'_lTensor_antipode_map_ofFibre` evaluates \(m (\mathrm{id} \otimes S)\) on
  \((\iota_f \otimes \iota_g)(t)\). If \(f = g^{-1}\), the result is \(\iota_f\)
  of the \(\tau_f\)-twisted product of \((\mathrm{id} \otimes S_H \circ (\kappa(f) \cdot))(t)\).
  For \(f \ne g^{-1}\), the product vanishes.
- `DoubleTwist.linearMap_ext_ofFibre` shows that linear maps out of `DoubleTwist r D` are equal
  if they agree on \(\iota_e y\) for homogeneous \(y\). It uses the decomposition
  \(F = \sum_e \iota_e(F(e))\) (`sum_ofFibre_evalFibre`) and the weight decomposition of \(F(e)\).
- `mul_antipode_rTensor_comul_ofFibre` proves the first axiom on \(\iota_e y\) with \(y \in H_a\)
  for central \(r\). It expands \(\Delta(\iota_e y)\) using `doubleTwistComul_ofFibre_of_mem`
  and \(\varepsilon(\iota_e y)\) using `doubleTwistCounit_ofFibre`. For \(e \ne 1\) every
  summand vanishes. For \(e = 1\) it writes \(1 = \sum_f \iota_f(1)\)
  (`one_eq_sum_ofFibre`), reindexes the sum over \(e_1\) by \(e_1 \mapsto e_1^{-1}\)
  (`Fintype.sum_equiv (Equiv.inv E)`) and compares summands with
  `lift_twistMul_rTensor_antipode_comul` and `units_mul_inv_mul_mul`.
- `mul_antipode_lTensor_comul_ofFibre` proves the second axiom on \(\iota_e y\). For \(e = 1\)
  it compares summands using `lift_twistMul_lTensor_antipode_comul`, the symmetry
  \(\tau_{e_1}(a, -a) = \tau_{e_1}(-a, a)\) from `isSymmetricCocycle_τ`,
  `DoubleTwistDatum.σ_inv_comm` and `units_mul_inv_mul_mul`.
- `isDoubleTwistAntipode_of_isCentral` deduces both fields of `IsDoubleTwistAntipode r D` from
  the two fibre computations using `DoubleTwist.linearMap_ext_ofFibre`.
- `doubleTwistAntipodeStatement` proves `DoubleTwistAntipodeStatement` by
  `isDoubleTwistAntipode_of_isCentral`.

## Relation to the literature

Definition 3.12 (p. 109) of M. H. Weissman's *Split metaplectic groups and their L-groups*,
J. reine angew. Math. 696 (2014), §3.4, defines compatible pairs of twists. Theorem 3.14
and its proof (pp. 109–111) show that a compatible pair gives a bialgebra, and a Hopf algebra
when the multiplicative twist is convolution-invertible (Definition 3.13, p. 109).
Weissman obtains the antipode through Schauenburg's construction on p. 111.
Theorem 3.16 (p. 112) records that his double twist is a commutative Hopf algebra. The module
`Langlands.RingTheory.Coalgebra.GroupAlgebraDoubleTwist` explains how `DoubleTwist r D` is
the special case of Weissman's double twist in which both twists see only the weights for a
central grading and the functions on the Galois group factor through a finite quotient \(E\).
In this setting the scalar \(\kappa_m(e)\) is chosen as the inverse of the two twist factors
left by the antipode computation on the fibre over \(e\). The proof verifies that this
choice gives both antipode equations on the homogeneous elements of each fibre.
