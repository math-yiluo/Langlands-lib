# Irreducible subrepresentations and quotients of regrouped products

This file states one proposition, `KPProductConstituentFactorsStatement`, and does not prove
it. It says that an irreducible subrepresentation (or quotient) of a product of genuine
representations of Kazhdan–Patterson covers, regrouped into inner products, is a
subrepresentation (or quotient) of a product of irreducible constituents of the inner products.

## Setting

The covers are those of `KPProductAssociativityStatement` (module
`KPProductAssociativityStatement`), with the same quantifiers. \(F\) is a nonarchimedean local
field, \(n > 0\) is invertible in \(F\) and \(F\) contains a primitive \(n\)-th root of unity.
\(H\) is the Hilbert pairing `KTheory.hilbertNormResiduePairing` or its inverse, \(c\) is an
integer, and for every \(s\) the cover \(G_s\) of \(\mathrm{GL}_s(F)\) is given by the cocycle

```text
G s = (steinbergKPCocycle (hc s) (ψ s) n hn hA H 0).pointwiseMul (determinantTwist H c),
```

where `ψ s` is a character of the kernel of the Steinberg projection with
`ψ s (typeASteinbergDefect α x y) = H⁻¹ x y`. `D s` is a local splitting giving \(G_s\) its
topology and \(\varepsilon\) is a faithful character of the \(n\)-th roots of unity; all
representations are genuine for \(\varepsilon\).

## The statement

The data are those of `KPProductAssociativityStatement` without the outer representations
\(X_i\) and without \(\tau_C\):

- a nonempty block shape \(C\) of \(r\) with \(k\) blocks, and for each block \(i\) a nonempty
  block shape \(S_i\) of its size; the flattened shape `C.flatten S` lists the blocks of
  \(S_1\), then those of \(S_2\), and so on, numbered by `finSigmaFinEquiv`;
- irreducible genuine representations \(\varphi_{i,l}\) of the covers of the blocks of the
  \(S_i\);
- for each \(i\), a metaplectic tensor product \(\tau_{S,i}\) of \((\varphi_{i,l})_l\) on the
  covered Levi of \(S_i\) in \(G_{C_i}\) (`IsGenuineMetaplecticTensorProduct`), for comparison
  data \(m_{S,i}\) and any character \(\omega_{S,i}\) of the centre of \(G_{C_i}\);
- comparison data \(m_C\) for the block Levi cocycle of \(C\);
- a metaplectic tensor product \(\tau_B\) of the concatenated family \((\varphi_{i,l})_{(i,l)}\)
  on the covered Levi of `C.flatten S`, for comparison data \(m_B\) and a character \(\omega\)
  of the centre of \(G_r\).

Write \(I_{S,i}\) for the normalized induction (`kpNormalizedInduction`) of \(\tau_{S,i}\) in
\(G_{C_i}\), the product \((\varphi_{i,1}\times\varphi_{i,2}\times\cdots)_{\omega_{S,i}}\), and
\(I_B\) for that of \(\tau_B\) in \(G_r\), the product of all the \(\varphi_{i,l}\). Call a pair
\((X,\tau_C)\) a *factorization through constituents* if

- each \(X_i\) is an irreducible genuine representation of \(G_{C_i}\) and a subquotient of
  \(I_{S,i}\) (`SmoothRep.IsSubquotient`), and
- \(\tau_C\) is a metaplectic tensor product of \((X_i)_i\) on the covered Levi of \(C\), for
  \(m_C\) and \(\omega\).

Let \(Z\) be an irreducible genuine representation of \(G_r\).

1. If \(Z\) is a subrepresentation of \(I_B\) (`SmoothRep.IsSubrepresentation`: there is an
   injective intertwiner \(Z\to I_B\)), then there is a factorization through constituents
   \((X,\tau_C)\) such that \(Z\) is a subrepresentation of the normalized induction of
   \(\tau_C\), the product \((X_1\times\cdots\times X_k)_\omega\).
2. If \(Z\) is a quotient of \(I_B\) (`SmoothRep.IsQuotient`: there is a surjective
   intertwiner \(I_B\to Z\)), then there is a factorization through constituents
   \((X,\tau_C)\) such that \(Z\) is a quotient of the normalized induction of \(\tau_C\).

The comparison data \(m_C\) are arbitrary and given in advance; only \(X\) and \(\tau_C\) are
asserted to exist.

## Origin

Kaplan, Lapid and Zou, *Classification of irreducible representations of metaplectic covers of
the general linear group over a non-archimedean local field*, Represent. Theory 27 (2023),
Proposition 5.2 (printed p. 1069), parts (1) and (4):

- (1) the Bernstein–Zelevinsky product \((\pi_1\times\cdots\times\pi_k)_\omega\) is multiexact
  and multiadditive as a functor of representations with fixed central characters;
- (4), relation (5.3): \((\pi_1\times\pi_2\times\pi_3)_\omega\simeq((\pi_1\times\pi_2)\times
  \pi_3)_\omega\simeq(\pi_1\times(\pi_2\times\pi_3))_\omega\), where the inner products are
  taken for any compatible central characters.

They derive (1) from the multiexactness of the metaplectic tensor product and the exactness of
parabolic induction, and (5.3) from the associativity of the metaplectic tensor product
(Corollary 4.11), its compatibility with parabolic induction (Proposition 5.1) and induction in
stages.

The proposition is the following consequence, stated without products of reducible
representations, which `IsGenuineMetaplecticTensorProduct` does not describe. By (5.3),
\(I_B\cong(I_{S,1}\times\cdots\times I_{S,k})_\omega\). Composition series of the
\(I_{S,i}\) and multiexactness give a filtration of \(I_B\) whose graded pieces are the products
\((X_1\times\cdots\times X_k)_\omega\) of Jordan–Hölder constituents \(X_i\) of the
\(I_{S,i}\). If \(Z\) is an irreducible subrepresentation of \(I_B\), the first step of the
filtration that contains \(Z\) maps \(Z\) injectively into its graded piece. If \(Z\) is an
irreducible quotient, the first step on which the quotient map is nonzero maps onto \(Z\), and
the map factors through its graded piece. In the linear case (\(n=1\)) this is the familiar
argument with the exactness of parabolic induction in each factor (Bernstein and Zelevinsky,
*Induced representations of reductive p-adic groups. I*, Ann. Sci. ÉNS 10 (1977), §1.9,
Proposition (a), printed p. 445).

## Use

For a product \(Z(\Delta_1)\times\cdots\times Z(\Delta_k)\) of segment representations, take
\(C\) to group two adjacent segments \(\Delta_j,\Delta_{j+1}\) into one block and leave the
others alone. The proposition gives an irreducible subquotient of the pair product as its
replacement factor. When the pair product has length two,
`SmoothRep.isSubrepresentation_or_isQuotient_of_isSubquotient` places the factor among the
irreducible subrepresentations or irreducible quotients. The linked-pair argument uses the
additional endpoint information in Proposition 7.4 to identify the irreducible socle of
a weakly preceding pair. This contributes the local exchange in the exhaustion proof
(Mínguez–Sécherre, *Représentations banales de GL_m(D)*, Compos. Math. 149 (2013), §5.7,
printed p. 693–694, following Zelevinsky, *Induced representations of reductive p-adic groups.
II*, Ann. Sci. ÉNS 13 (1980), §6.7).
