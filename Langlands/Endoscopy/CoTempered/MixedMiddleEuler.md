# The Euler polynomial for a mixed pair

`MixedOperators.Middle.Realizes c ha φ Q` records the automorphic part of
`MixedOperators.HasParameter` for a positive rank. It says that the Artin image
of the class of \(\phi\) has an automorphic representative equivalent to \(Q\).
`Realizes.trans` composes this equivalence with a change of representation,
and `Realizes.irred_adm` transports irreducibility and admissibility from the
automorphic representative. These statements apply also when the chosen
representative of a row has been replaced by an equivalent pinned pullback.

Suppose \(Q,P\) realize \(\phi,\rho\) for the Artin convention of a full
geometric correspondence \(c\) over \(K\). `Realizes.pair` identifies every
certified block polynomial \(L\) of \(Q\times P^\vee\) with the Euler
polynomial
\[
 L(X)=\det(1-X\operatorname{Fr}_K\mid(\ker N)^{I_K})
 \quad\text{for}\quad
 (r,N)=\operatorname{localWDPair}_K(\phi^\vee\otimes\rho).
\]
Here \(\operatorname{Fr}_K\) is geometric Frobenius. The same comparison
applies to the base row and the distinguished row.

The argument is a consequence of the dual and pair-factor clauses of
`IsFullCorrespondence`. Write \(D\) for the geometric Weil–Deligne class of
\(\phi^\vee\) and \(H\) for that of \(\rho\). Compatibility of specialization
with duality identifies the class of \(Q\) with \(c(D)\). The class of \(P\)
is \(c(H^\vee)\). Applying `GLNormalization.artin_smoothDual` to \(H^\vee\)
and using involutivity identifies \(c(H)\) with the smooth dual of the
class of \(P\). The equivalence on the second representative reverses
direction under smooth duality.

After writing each positive rank as a successor, the block certificate is
a Langlands pair certificate. `IsLanglandsPairLPolynomial.saturated` lets
the Langlands data use the larger carrier universe required for an
automorphic class certificate, preserving the polynomial. Uniqueness of
that polynomial identifies it with the one supplied by pair compatibility.
`Parameter.localWDClass_tensor` then identifies the tensor class with the
specialization of \(\phi^\vee\otimes\rho\). The equality of reciprocal
rational functions gives the displayed equality by injectivity of inversion
and of the polynomial map into the rational function field.
