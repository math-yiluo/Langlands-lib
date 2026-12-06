# The coalgebra axioms for the central double twist

The module `Langlands.RingTheory.Coalgebra.GroupAlgebraDoubleTwistCoalgebra` proves the
proposition `Langlands.RingTheory.GroupAlgebraComodule.DoubleTwistCoalgebraStatement` from
`Langlands.RingTheory.Coalgebra.GroupAlgebraDoubleTwist`. The theorem

```lean
theorem Langlands.RingTheory.GroupAlgebraComodule.doubleTwistCoalgebraStatement :
    DoubleTwistCoalgebraStatement.{u, v, w, x}
```

has the four independent universe parameters of the statement (`u` for \(R\), `v` for \(M\),
`w` for \(H\), `x` for \(E\)). It asserts that for every
commutative ring \(R\), additive commutative group \(M\), commutative \(R\)-Hopf algebra \(H\),
finite group \(E\) with decidable equality, bialgebra homomorphism
\(r : H \to R[M]\) with `IsCentral r` and twisting data `D : DoubleTwistDatum R M E`, the
twisted comultiplication `doubleTwistComul r D` is coassociative and the counit
`doubleTwistCounit r D` satisfies both counit laws, i.e. `IsDoubleTwistCoalgebra r D` holds.
The theorem `isDoubleTwistCoalgebra hr D` gives this for fixed data. The construction
`DoubleTwist.coalgebra` uses this result to give `DoubleTwist r D` a Mathlib `Coalgebra`
structure.

## Notation

Following `Langlands.RingTheory.Coalgebra.GroupAlgebraDoubleTwist`, \(\iota_e\) denotes `ofFibre r D e`,
\(\Delta_H\) and \(\varepsilon_H\) are the comultiplication and counit of \(H\),
\(H_m\) is `weightSubmodule (coaction r).toLinearMap m` and \(P_m\) is
`weightProj (coaction r).toLinearMap m`, the projection to the component of weight \(m\).
For \(x \in H_m\) the statement module proves (`doubleTwistComul_ofFibre_of_mem`)

\[
\Delta(\iota_e x) = \sum_{e_1 \in E} \sigma_m(e_1, e_1^{-1} e)\,
(\iota_{e_1} \otimes \iota_{e_1^{-1} e})\,\Delta_H(x).
\]

## Reduction to homogeneous fibre elements

By `DoubleTwist.linearMap_ext`, two \(R\)-linear maps out of `DoubleTwist r D` are equal if they
agree on \(\iota_e x\) for every \(e \in E\) and every \(x \in H_m\), \(m \in M\). Every
\(F\) is \(\sum_e \iota_e(F(e))\) (`sum_ofFibre_evalFibre`), and every element of \(H\) is a
sum of homogeneous ones (`induction_on_weights` with `isComodule_coaction r`). All three
axioms are equalities of linear maps and are proved this way.

## The counit laws

By `doubleTwistCounit_comp_ofFibre`, \(\varepsilon \circ \iota_e\) is \(\varepsilon_H\) if
\(e = 1\) and \(0\) otherwise (from `doubleTwistCounit_ofFibre`).

In the left counit law `rTensor_doubleTwistCounit_comp_comul`
(\((\varepsilon \otimes \mathrm{id}) \circ \Delta = 1 \otimes -\)), the summand \(e_1\) at
\(\iota_e x\) becomes
\(\sigma_m(e_1, e_1^{-1}e)\,(\varepsilon \iota_{e_1} \otimes \iota_{e_1^{-1}e})\Delta_H x\)
by `LinearMap.rTensor_map`. It vanishes for \(e_1 \neq 1\) (`TensorProduct.map_zero_left`).
For \(e_1 = 1\), the coefficient is \(\sigma_m(1, e) = 1\) (field `σ_one_left`) and
\((\varepsilon_H \otimes \iota_e)\Delta_H x = 1 \otimes \iota_e x\) by the counit law
`Coalgebra.rTensor_counit_comul` of \(H\).

In the right counit law `lTensor_doubleTwistCounit_comp_comul`
(\((\mathrm{id} \otimes \varepsilon) \circ \Delta = - \otimes 1\)), only \(e_1 = e\) survives
(\(e_1^{-1}e = 1\) iff \(e_1 = e\), `inv_mul_eq_one`). Its coefficient is
\(\sigma_m(e, 1) = 1\) (field `σ_one_right`), and
`Coalgebra.lTensor_counit_comul` finishes.

## Coassociativity

The lemma `doubleTwistComul_comp_ofFibre_comp_weightProj` gives the following equality of
linear maps \(H \to\) `DoubleTwist r D ⊗ DoubleTwist r D`.

\[
\Delta \circ \iota_e \circ P_m = \sum_{f \in E} \sigma_m(f, f^{-1} e)\,
(\iota_f \otimes \iota_{f^{-1}e}) \circ \Delta_H \circ P_m ,
\]

by `doubleTwistComul_ofFibre_of_mem` applied to \(P_m z \in H_m\) (`weightProj_mem`).

Let \(x \in H_m\). Since \(r\) is a bialgebra map, \((P_m \otimes \mathrm{id})\Delta_H x
= \Delta_H x\) by `rTensor_weightProj_comul`. Centrality gives
\((\mathrm{id} \otimes P_m)\Delta_H x = \Delta_H x\) by `lTensor_weightProj_comul`.
The two expansions insert \(P_m\) using these identities and apply the displayed formula.
Write
\(T(f_1, f_2, f_3) = (\iota_{f_1} \otimes (\iota_{f_2} \otimes \iota_{f_3}))
(\mathrm{id} \otimes \Delta_H)\Delta_H x\).

- The lemma `assoc_rTensor_doubleTwistComul_map_comul` gives
  \(\mathrm{assoc}\,(\Delta \otimes \mathrm{id})(\iota_{e_1} \otimes \iota_{e_2})\Delta_H x
  = \sum_f \sigma_m(f, f^{-1}e_1)\, T(f, f^{-1}e_1, e_2)\). The last step moves
  \(\mathrm{assoc}\) past the tensor maps (`TensorProduct.map_map_assoc`) and uses
  coassociativity of \(H\) (`Coalgebra.coassoc_apply`).
- For central \(r\), `lTensor_doubleTwistComul_map_comul` gives
  \((\mathrm{id} \otimes \Delta)(\iota_{e_1} \otimes \iota_{e_2})\Delta_H x
  = \sum_g \sigma_m(g, g^{-1}e_2)\, T(e_1, g, g^{-1}e_2)\).

The lemma `doubleTwistComul_coassoc` compares the two sides of coassociativity at
\(\iota_e x\), namely

\[
\sum_{e_1, f} \sigma_m(e_1, e_1^{-1}e)\,\sigma_m(f, f^{-1}e_1)\,
T(f, f^{-1}e_1, e_1^{-1}e)
\quad\text{and}\quad
\sum_{f, g} \sigma_m(f, f^{-1}e)\,\sigma_m(g, g^{-1}f^{-1}e)\,T(f, g, g^{-1}f^{-1}e).
\]

After exchanging the sums on the left (`Finset.sum_comm`), the summand \((f, e_1)\) on the left
is matched with the summand \((f, f^{-1}e_1)\) on the right (`Fintype.sum_equiv` with
`Equiv.mulLeft f⁻¹`). With \(f_1 = f\), \(f_2 = f^{-1}e_1\), \(f_3 = e_1^{-1}e\) (so that
\(f_1 f_2 = e_1\), \(f_2 f_3 = f^{-1}e\) and \(f_2^{-1}f^{-1}e = f_3\)) the tensors agree and
the coefficients are \(\sigma_m(f_1 f_2, f_3)\,\sigma_m(f_1, f_2)\) and
\(\sigma_m(f_1, f_2 f_3)\,\sigma_m(f_2, f_3)\), equal by the cocycle identity (field
`σ_cocycle`), read in \(R^\times\) and mapped to \(R\) by `Units.val_mul`.

`isDoubleTwistCoalgebra` assembles the three laws, and `doubleTwistCoalgebraStatement`
introduces the data of the statement and applies it.

Two private lemmas, `tensorMap_sum_left` and `tensorMap_sum_right`, distribute
`TensorProduct.map` over a finite sum of linear maps in either argument (induction on the
finset with `TensorProduct.map_add_left`, `TensorProduct.map_add_right`).

## Sources

M. H. Weissman, *Split metaplectic groups and their L-groups*, J. reine angew. Math. 696
(2014), 89–141, §3. Weissman twists the comultiplication of
\(\mathcal{O}(\Gamma) \otimes \mathcal{O}(\tilde G^\vee)\) by a \((1,2)\)-cocycle
(§3.2, Definition 3.2, p. 105) and states that the twist is a coassociative coalgebra with the
same counit (Proposition 3.4, p. 105, whose proof refers to Majid's book). Proposition 3.5
(pp. 105–106) obtains such cocycles from functions \(\sigma(y; \gamma_1, \gamma_2)\) that are,
for each \(y\), normalized 2-cocycles in \((\gamma_1, \gamma_2)\) (its conditions (4) and (5)).
These conditions give the fields `σ_one_left`, `σ_one_right` and `σ_cocycle` here, indexed by
weights \(m\) and with \(\Gamma\) replaced by the finite group \(E\). Theorem 3.14
(p. 109) states that a compatible pair of cocycles gives a bialgebra. Its proof (p. 110)
takes the coalgebra axioms from Proposition 3.4. The computation in this module derives the
coalgebra axioms directly from the definitions in
`Langlands.RingTheory.Coalgebra.GroupAlgebraDoubleTwist`, where the twists depend on central
weights and factor through \(E\).
