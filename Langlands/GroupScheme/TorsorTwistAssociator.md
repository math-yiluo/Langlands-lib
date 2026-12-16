# Associativity of twisting by commutative torsors

Take two torsors \(P,P'\) under a commutative group scheme \(H\)
and a \(G\)-torsor \(R\) with an \(H\)-action. Fix a balanced product
\(A=P*P'\), a twist \(W\) of \(R\) by \(A\), a twist \(U\) of
\(R\) by \(P'\), and a twist \(V\) of \(U\) by \(P\) using the
residual action. These products and twists are inputs, with each letter
also denoting its output torsor.

`TwistedTorsor.associator` is the equivariant isomorphism \(W\to V\)
with formula
\[
 q_W(q_A(p,p'),r)\ \longmapsto\ q_V(p,q_U(p',r)).
\]
To construct it, first regard \(r\) as a parameter. The right side is
balanced in \(p,p'\). Indeed, invariance of \(q_V\) moves translation
of \(p\) onto its second argument, where the formula for the residual
action and invariance of \(q_U\) give the corresponding translation of
\(p'\). Thus `ContractedProduct.exists_param` gives a map on
\(R\times_S A\). After swapping the factors, this map is diagonally
invariant and \(G\)-equivariant, as can be checked after lifting a
point of \(A\) to representatives. `existsUnique_equivariant` descends
it through \(q_W\), and `EquivariantMap.toHom` makes it an isomorphism.

`triple_ext` checks equality on precisely the representatives in the
formula, proving uniqueness of the associator. Applying the formula
after translation or composition with a descended section proves
`associator_compatible` for the residual \(H\)-actions and
`associator_descend` for every invariant equivariant map from \(R\).
