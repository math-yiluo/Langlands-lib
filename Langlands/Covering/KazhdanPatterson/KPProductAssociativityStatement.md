# Associativity of products of genuine representations

This file states two propositions and does not prove them. Both concern
the Kazhdan–Patterson covers of `KPTwoSegmentProductStatement`: for each
\(s\), \(G_s\) is the degree-\(n\) cover of \(\mathrm{GL}_s(F)\) defined by
the Steinberg pushout of parameter zero twisted by the determinant twist
with parameter \(c\), and the Hilbert pairing is either the norm residue
pairing or its inverse. Products are normalized inductions
`kpNormalizedInduction` of metaplectic tensor products in the sense of
`IsGenuineMetaplecticTensorProduct`, which requires the tensor product to
be irreducible.

## A product with one factor

`KPOneBlockProductStatement` takes \(m>0\), an irreducible genuine
representation \(\pi\) of \(G_m\), and a character \(\omega\) of the centre
of \(G_m\) through which the centre acts on \(\pi\). Let \(\tau\) be a
metaplectic tensor product of the one-term family \((\pi)\) on the covered
Levi of the one-block shape `oneBlock m hm`, for \(\omega\). The
proposition says that the normalized induction of \(\tau\) along the
one-block shape is isomorphic to \(\pi\).

This is Kaplan–Lapid–Zou, Remark 4.9, together with the fact that
induction along a single block is induction from the whole group. By that
remark, the metaplectic tensor product of a single irreducible \(\pi\) for
a character \(\omega\) that agrees with the central character of \(\pi\) on
\(Z(G_m)\cap H_m\) is \(\pi\cdot\chi\), where \(H_m\) is the preimage of
\(\{g:\det g\in F^{\times n}\}\) and \(\chi\) is a character of
\(G_m/H_m\) extending \(\omega\) divided by the central character of
\(\pi\). The hypothesis that \(\omega\) is the central character of \(\pi\)
lets \(\chi\) be trivial. Without it, \(\tau\) can differ from \(\pi\) by
such a twist.

The proposition lets products of the next statement have blocks that are
not refined. For example, the inner products of relation (5.3) below have
a one-block inner shape for the factor \(\pi_3\) or \(\pi_1\).

## Regrouping the factors of a product

`KPProductAssociativityStatement` takes a nonempty block shape \(C\) of
\(r\) with \(k\) blocks and, for each block \(i\) of \(C\), a block shape
\(S_i\) of the size of that block with at least one block. The flattened
shape `C.flatten S` lists the blocks of \(S_1\), then those of \(S_2\),
and so on. Its block number \(k'\) is the block \(l\) of \(S_i\), where
\((i,l)\) is `finSigmaFinEquiv.symm k'`. This is the numbering
`flattenBlockEquiv`, and the sizes agree by definition. The data are:

- irreducible genuine representations \(\varphi_{i,l}\) of the covers of
  the blocks of the \(S_i\), and irreducible genuine representations
  \(X_i\) of the covers of the blocks of \(C\);
- for each \(i\), a metaplectic tensor product \(\tau_{S,i}\) of
  \((\varphi_{i,l})_l\) on the covered Levi of \(S_i\) in
  \(G_{C_i}\), for a comparison \(m_{S,i}\) and any character
  \(\omega_{S,i}\) of the centre of \(G_{C_i}\);
- a metaplectic tensor product \(\tau_C\) of \((X_i)_i\) on the covered
  Levi of \(C\), and one, \(\tau_B\), of the concatenated family
  \((\varphi_{i,l})_{(i,l)}\) on the covered Levi of `C.flatten S`, both
  for the same character \(\omega\) of the centre of \(G_r\).

Write \(I_{S,i}=(\varphi_{i,1}\times\cdots)_{\omega_{S,i}}\) for the
normalized induction of \(\tau_{S,i}\) in \(G_{C_i}\), and
\(I_C=(X_1\times\cdots\times X_k)_\omega\) and
\(I_B=(\varphi_{1,1}\times\cdots)_\omega\) for the normalized inductions of
\(\tau_C\) and \(\tau_B\) in \(G_r\). The proposition has three
conclusions.

- If every \(X_i\) is a subrepresentation of \(I_{S,i}\)
  (`SmoothRep.IsSubrepresentation`: there is an injective intertwiner),
  then \(I_C\) is a subrepresentation of \(I_B\).
- If every \(X_i\) is a quotient of \(I_{S,i}\) (`SmoothRep.IsQuotient`:
  there is a surjective intertwiner), then \(I_C\) is a quotient of
  \(I_B\).
- If every \(X_i\) is isomorphic to \(I_{S,i}\), then \(I_C\) is isomorphic
  to \(I_B\).

## Relation to the source

Kaplan, Lapid and Zou, Proposition 5.2(4), relation (5.3), says that for
three genuine representations with central characters,
\[
(\pi_1\times\pi_2\times\pi_3)_\omega\;\cong\;((\pi_1\times\pi_2)\times\pi_3)_\omega
\;\cong\;(\pi_1\times(\pi_2\times\pi_3))_\omega .
\]
The inner products \(\pi_1\times\pi_2\) and \(\pi_2\times\pi_3\) are taken
for any compatible central characters, which by their Remark 4.12 do not
matter. They derive (5.3) from Corollary 4.11, the associativity of the
metaplectic tensor product, from Proposition 5.1, which says that the
metaplectic tensor product commutes with parabolic induction, and from
the transitivity of parabolic induction.

An inner product such as \(\pi_1\times\pi_2\) is in general reducible, and
`IsGenuineMetaplecticTensorProduct` only describes irreducible tensor
products. This file therefore states the consequences of (5.3) for
irreducible representations \(X_i\) related to the inner products, for
any number of outer blocks and any refinement. The isomorphism conclusion
with \(C=(r_1+r_2,r_3)\), \(S_1=(r_1,r_2)\), \(S_2=(r_3)\) and
\(X_1\cong\pi_1\times\pi_2\) irreducible is the first isomorphism of (5.3).
The subrepresentation and quotient conclusions follow in the same way
from the exactness of the metaplectic tensor product in each variable
(their Corollary 4.7 and the paragraph after Remark 4.9) and of parabolic
induction. The inner characters \(\omega_{S,i}\) are arbitrary, as in
Remark 4.12.

This file does not state the functorial form of (5.3), the metaplectic
tensor product of reducible representations, or the multiexactness of
the product in Proposition 5.2(1).

## Sources

- E. Kaplan, E. Lapid and J. Zou, *Classification of irreducible
  representations of metaplectic covers of the general linear group over
  a non-archimedean local field*, Representation Theory 27 (2023),
  §4.2 Corollary 4.7, Remarks 4.9 and 4.12 and Corollary 4.11
  (pp. 1065–1066), §5.1 Proposition 5.1 (p. 1068), and §5.2
  Proposition 5.2(4) with its proof (p. 1069).
  [Journal article](https://doi.org/10.1090/ert/659)
