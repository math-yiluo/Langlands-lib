# Scalar extension of the level Hecke action and its multiplicity spaces

## Hecke multiplicity spaces

Let \(K\) be a compact open subgroup of a topological group \(G\). A map
of coefficient vector spaces between two modules over the level Hecke
algebra \(\mathcal H_k(G,K)\) is Hecke-linear if it intertwines the action
of every double coset. `linearMapOfCommutesDoubleCoset` constructs the
Hecke-linear map by induction on the span in `span_doubleCoset`.
`heckeHomIntertwinersEquiv` uses this construction and restriction of
scalars to identify the Hecke Hom space with the subspace of
intertwiners of the double-coset operators.

For a field extension \(L/k\), suppose the modules \(X,Y\) and
\(X_L,Y_L\) over the Hecke algebras with coefficients \(k,L\), respectively,
are related by coefficient-linear isomorphisms
\(L\otimes_k X\simeq X_L\), \(L\otimes_k Y\simeq Y_L\) that carry
each extended double-coset operator to the operator at coefficients \(L\).
When \(X\) is finite-dimensional, `heckeHomBaseChangeEquiv` identifies
\(L\otimes_k\operatorname{Hom}_{\mathcal H_k(G,K)}(X,Y)\) with
\(\operatorname{Hom}_{\mathcal H_L(G,K)}(X_L,Y_L)\). It applies
`Langlands.operatorIntertwinersBaseChangeEquiv` and conjugates the
intertwining maps by the two isomorphisms.
`nontrivial_heckeHom_iff_of_baseChange` uses faithful flatness of \(L/k\)
to deduce that the two Hecke Hom spaces are nonzero simultaneously.

For a smooth representation \(\pi\), `fixedVectorsBaseChangeEquiv`
specializes the fixed-vector scalar extension of
`Langlands.Shimura.ScalarExtensionFixedVectors` using a trivial auxiliary
action. `fixedVectorsBaseChangeEquiv_heckeOperator` proves compatibility
with the operator between any two compact open levels. It checks pure
tensors by `heckeOperator_apply_out` and distributes the tensor over the
finite sum of the same coset translations, then extends by additivity.
`fixedVectorsBaseChangeEquiv_doubleCoset` gives the resulting compatibility
with the level Hecke algebra generators when both levels are \(K\).

## The coefficient homomorphism and its action

`changeCoefficientRing` sends a finitely supported Hecke function to the
function obtained by applying a coefficient ring homomorphism to each
value. Invariance follows from the same permutation action on the coset
space in both coefficient rings. The convolution formula expresses each
product coefficient as a finite sum of products, so coefficient change is a
ring homomorphism. The double-coset functions have values zero and one.
Their images span the Hecke algebra over the new coefficient ring.

For a smooth representation `V` over a field `k` and an extension `M/k`,
`fixedVectorsBaseChangeEquiv` uses the canonical comparison
`M ⊗[k] V^K ≃ (M ⊗[k] V)^K`. The underlying comparison is the one in
`ScalarExtensionFixedVectors`, applied with a trivial commuting action.
`FixedVectorsHeckeScalarExtensionStatement` says that this equivalence
intertwines each scalar-extended Hecke operator on the source with the
action of the coefficient-changed Hecke function on the target.

`fixedVectorsBaseChangeEquiv_hecke` proves the comparison on pure tensors by
expanding the Hecke action as a finite sum of coset translates. The action
on the tensor factors and linearity give the same sum on each side, and
additivity gives the result for all tensors. This verifies the algebraic
coefficient change for the level Hecke actions used in Kottwitz, *On the
λ-adic representations associated to some simple Shimura varieties*, Invent.
Math. 108 (1992), §1, p. 655.
