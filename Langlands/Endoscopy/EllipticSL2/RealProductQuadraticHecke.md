# Principal comparison for Hecke characters of the quadratic field

Let \(K\) be a number field, \(d\) a nonsquare in \(K\), and
\(L=K[\sqrt d]\). The local instance `quadraticNumberField` equips
`Extension d` with its number field structure by finiteness over \(K\).
Take a finite family \(r\) of distinct real places at which \(d\)
remains nonsquare. Let \(\xi\) be any Hecke character of \(L\).

At the real place \(r_i\), `quadraticEmbedding` is the composite
of base change of the quadratic algebra with `complexCoordinates`.
This determines an infinite place \(w_i\) of \(L\). It restricts to
\(r_i\) on \(K\), so the \(w_i\) are distinct. Each is complex since
a real embedding inducing that place would send the quadratic generator
to a real square root of \(r_i(d)\), where \(r_i(d)\) here means the
image under the real field embedding.

`orientedCompletion` identifies the chosen complex coordinate with
\(L_{w_i}\). The representative complex embedding of \(w_i\) is either
the chosen embedding or its conjugate. In the latter case the proof
composes complex conjugation with the inverse of the completion
isomorphism. In both cases `orientedCompletion_apply` recovers the
canonical image in the completion of every \(x\in L\).

`quadraticReal` pulls \(\xi_{w_i}\) back along this identification and
the chosen coordinate on the real quadratic algebra. Continuity of
these maps and `auxiliaryCharacter_smooth_iff` prove smoothness.
`quadraticReal_apply` identifies the value on the local extension of
a global element \(x\in L^\times\) with the infinite component on its
diagonal idele.

For that same \(x\), `quadraticComplement` multiplies the factors at
all other infinite places and the finite factors on the union of
`multiplicativeIntegralControl` for \(\xi\) and `nonunitPlaces` for
the diagonal idele of \(x\), both taken over \(L\).
Writing \(C_\xi(x)\) for this product, `quadratic_product` proves
\[
 C_\xi(x)\,
 \operatorname{character}(\texttt{quadraticReal}\ r\ d\ \xi)
      (\texttt{principalPairs}\ r\ x)=1.
\]
This is an internal specialization of `diagonal_multiplicative_product`.
On the chosen section `auxiliaryMu_section` gives exactly the selected
local characters. Injectivity of \(i\mapsto w_i\) lets the proof combine
their product with the complementary infinite product and apply the
diagonal formula over \(L\). No factorization of \(\xi\) through a norm
to \(K\) is assumed.
