# Polynomial preimages under the maps \(\Gamma_C\)

Let \(\mathfrak g\) be a finite-dimensional complex Lie algebra with
enveloping algebra \(U = U(\mathfrak g)\) and degree filtration
\((U_N)\). Let \(\mathfrak h\) be a Lie subalgebra and \(Q\) a subspace
such that \(Q \cup \mathfrak h\) spans \(\mathfrak g\). For an endomorphism
\(C\) of \(Q\), the module defines
\[
  \Gamma_C = \texttt{hcFamilyMap H Q C} :
  \texttt{symmetricTensors}\ Q \otimes S(\mathfrak h) \to U.
\]
This is the map `hcSymMapOf` of `HarishChandraShiftedMap` for the
operators \(y \mapsto R_y - \operatorname{ad}_{C y}\) (`hcOperator`, with
\(C\) composed with the inclusion \(Q \hookrightarrow \mathfrak g\)).

## Main result

`exists_polyFamily_preimage`: for every \(V \in U\) there is a polynomial
family \(u\) on \(\operatorname{End}(Q)\) with values in
\(\texttt{symmetricTensors}\ Q \otimes S(\mathfrak h)\) (`polyFamilies`
of `Langlands.Algebra.PolynomialFamilies`) such that
\[
  \Gamma_C\bigl(u(C)\bigr) = V \qquad\text{for every } C \in
  \operatorname{End}(Q).
\]
The statement assumes `FiniteDimensional ℂ L` and the spanning hypothesis
`Submodule.span ℂ (Q ∪ H) = ⊤`.

## Proof

1. *The maps depend polynomially on \(C\).* By `hcOperator_comp_eq`,
   \(R_y - \operatorname{ad}_{C y}\) is the constant \(R_y\) minus the
   image of \(C y\) under the linear map \(x \mapsto \operatorname{ad}_x\). Since \(Q\) is
   finite-dimensional, \(C \mapsto C y\) is a polynomial family
   (`linearMap_mem_polyFamilies`), so `hcOperator_mem_polyFamilies` holds.
   Induction over the tensor algebra (`lift_hcOperator_mem_polyFamilies`)
   uses closure under products (`bilin_mem_polyFamilies`). An induction
   over tensor products (`hcFamilyMap_mem_polyFamilies`) then shows that
   \(C \mapsto \Gamma_C(s)\) is a polynomial family for each fixed \(s\).
   Finally, `hcFamilyMap_apply_mem_polyFamilies` shows that
   \(C \mapsto \Gamma_C(u(C))\) is a polynomial family whenever \(u\) is.
2. *Lifting one filtration step.* Suppose \(U_N \le
   \Gamma_0(\texttt{boundedSym}\ N) + R\) for a subspace \(R\). Then
   `exists_polyFamily_boundedSym` shows the following. Every polynomial
   family \(v\) with values in \(U_N\) has a polynomial family \(s\) with
   values in \(\texttt{boundedSym}\ N\) such that \(v(C) - \Gamma_0(s(C))
   \in R\) for all \(C\). On a generator \(C \mapsto p(C)\, w\), take
   \(C \mapsto p(C)\, s_0\) with \(w - \Gamma_0(s_0) \in R\). Sums and scalar
   multiples follow.
3. *Induction on the degree* (`exists_polyFamily_preimage_of_mem`): every
   polynomial family \(v\) with values in \(U_N\) has a polynomial preimage
   family. A polynomial family with values in \(U_N\) is a polynomial
   family of \(U_N\) (`exists_polyFamilies_subtype`).
   - For \(N = 0\), \(U_0 = \mathbb C \cdot 1 = \Gamma_0(\mathbb C\,(1 \otimes
     1))\) (`degreeFiltration_zero_le_map`). On \(\texttt{boundedSym}\ 0\),
     all \(\Gamma_C\) agree with \(\Gamma_0\)
     (`hcSymMapOf_eq_of_mem_boundedSym_zero`). So step 2 with \(R = 0\)
     gives the preimage.
   - For \(N + 1\), step 2 with \(R = U_N\) is available by
     `degreeFiltration_le_map_sup`. It gives \(s\) with \(v(C) -
     \Gamma_0(s(C)) \in U_N\). By `hcSymMapOf_sub_mem`, \(\Gamma_C(s(C)) -
     \Gamma_0(s(C)) \in U_N\). So \(C \mapsto v(C) - \Gamma_C(s(C))\) is a
     polynomial family (step 1) with values in \(U_N\). By induction it is
     \(\Gamma_C(u'(C))\), and \(u = s + u'\) is a preimage of \(v\).
4. `exists_polyFamily_preimage` applies step 3 to the constant family
   \(V\), with \(N\) such that \(V \in U_N\) (`exists_mem_degreeFiltration`).
