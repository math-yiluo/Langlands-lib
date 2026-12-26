# The coefficients of \(\Gamma_\sigma\) as polynomials in \((\sigma - 1)^{-1}\)

Let \(\mathfrak g\) be a finite-dimensional complex Lie algebra, \(\mathfrak
h\) a split Cartan subalgebra (`IsSplitCartan`), and \(\mathfrak q\) the sum
of the nonzero weight spaces (`rootSubmodule H`). For a linear map
\(\sigma : \mathfrak g \to \mathfrak g\), let
\[
  \Gamma_\sigma = \texttt{symmetricHarishChandraMap H σ} :
  \texttt{symmetricTensors}\ \mathfrak q \otimes S(\mathfrak h) \to
  U(\mathfrak g)
\]
be Harish-Chandra's map (Moeglin and Waldspurger, *Stabilisation de la
formule des traces tordue*, IX.1.4). It sends \(X_1 \otimes \cdots \otimes
X_a \otimes m\) to \((R_{\sigma X_1} - L_{X_1}) \circ \cdots \circ
(R_{\sigma X_a} - L_{X_a})\,\tilde m\). The module shows that the
coefficients of an expansion of a fixed \(V \in U(\mathfrak g)\) through an
injective \(\Gamma_\sigma\) are a single polynomial function of any
endomorphism \(C\) of \(\mathfrak q\) with \((\sigma - 1) C = 1\). When
\(\sigma - 1\) is invertible on \(\mathfrak q\), this \(C\) is the inverse
\((\sigma - 1)|_{\mathfrak q}^{-1}\). In Moeglin and Waldspurger's lemma
IX.1.5 this is the source of the rationality of the coefficients. The
argument here does not follow their proof.

## Definitions

- `tensMap Q C`: the algebra endomorphism \(T(C)\) of the tensor algebra
  \(T(Q)\) extending \(C \in \operatorname{End}(Q)\).
  `tensMap_mem_symmetricTensors`: it preserves the symmetric tensors, since
  it sends \(y^{\otimes p}\) to \((C y)^{\otimes p}\). `symTensMap Q C` is
  its restriction to them.
- `transportFamily H Q u C`: for a family \(u\) on \(\operatorname{End}(Q)\)
  with values in \(\texttt{symmetricTensors}\ Q \otimes S(\mathfrak h)\),
  this is \(W(C) = (T(C) \otimes 1)(u(C))\).

## Results

1. `hcSymMapOf_symTensMap`: for any \(\varphi : Q \to
   \operatorname{End}(U)\), `hcSymMapOf H Q φ` composed with \(T(C) \otimes
   1\) is `hcSymMapOf H Q (φ ∘ C)`. Both sides are induced by algebra maps
   out of \(T(Q)\) that agree on \(Q\) (`lift_comp_tensMap`).
2. `twistedCommutator_comp_eq`: if \(\sigma(C y) - C y = y\) for all \(y\),
   then
   \[
     R_{\sigma(C y)} - L_{C y} = R_{y + C y} - L_{C y} = R_y -
     \operatorname{ad}_{C y}.
   \]
   So `symmetricHarishChandraMap_transportFamily` gives
   \[
     \Gamma_\sigma\bigl(W(C)\bigr) = \Gamma_C\bigl(u(C)\bigr),
   \]
   with \(\Gamma_C\) = `hcFamilyMap` of `HarishChandraPolyPreimage`.
3. `transportFamily_mem_polyFamilies`: if \(u\) is a polynomial family, then
   so is \(W\). First, \(C \mapsto T(C)\,t\) is a polynomial family for each
   \(t\) (`tensMap_mem_polyFamilies`, by induction over \(T(Q)\): \(C
   \mapsto C y\) is linear, and products are bilinear). It takes values in
   the symmetric tensors (`symTensMap_mem_polyFamilies`, through
   `exists_polyFamilies_subtype`). Tensoring with a fixed \(m\) is linear
   (`map_symTensMap_mem_polyFamilies`). The induction over the span of
   \(u\) uses `polySmul_mem_polyFamilies`.
4. `span_rootSubmodule_union_eq_top`: \(\mathfrak q \cup \mathfrak h\) spans
   \(\mathfrak g\). This holds because \(\mathfrak g\) is the sum of the
   weight spaces (`IsSplitCartan.iSup_weightSpace_eq_top`) and the zero
   weight space is \(\mathfrak h\) (`IsSplitCartan.weightSpace_zero`).
5. `eq_repr_of_isHarishChandraExpansion`: let \(Y\) be a basis of the
   symmetric tensors of \(\mathfrak q\) and \(B\) a basis of \(S(\mathfrak
   h)\). If \(\Gamma_\sigma\) is injective and \(\Gamma_\sigma(s) = V\), then
   every expansion \(a\) of \(V\) (`IsHarishChandraExpansion H σ Y B V a`)
   is the coordinate vector of \(s\) in the basis \(Y \otimes B\). Indeed,
   \(\Gamma_\sigma\) maps the linear combination of \(Y \otimes B\) with
   coefficients \(a\) to \(V\).
6. `exists_polyFunction_coeff`: for \(V \in U(\mathfrak g)\) and indices
   \((k, l)\), there is a polynomial function \(P\) on
   \(\operatorname{End}(\mathfrak q)\) (`polyFunctions`) with the following
   property. For every \(\sigma\) with \(\Gamma_\sigma\) injective, every
   \(C\) with \(\sigma(C y) - C y = y\) on \(\mathfrak q\), and every
   expansion \(a\) of \(V\) through \(\Gamma_\sigma\),
   \[
     a(k, l) = P(C).
   \]
   \(P\) depends only on \(\mathfrak h\), \(Y\), \(B\), \(V\) and \((k,
   l)\). To prove it, take the polynomial preimage family \(u\) of \(V\)
   under \(\Gamma_C\) (`exists_polyFamily_preimage`, applicable by item
   4). Let \(P(C)\) be the \((k,l)\)-coordinate of \(W(C)\). This is a
   linear form applied to the polynomial family \(W\) of item 3, hence a
   polynomial function (`mem_polyFunctions_of_mem_polyFamilies`). By item
   2, \(\Gamma_\sigma(W(C)) = V\), and item 5 identifies \(a\) with the
   coordinates of \(W(C)\).
