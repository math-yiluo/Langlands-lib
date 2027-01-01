# The Baer sum on the roots of a twisted Levi

`LeviRootSumStatement` specializes the last paragraph of Kaletha,
*On L-embeddings and double covers of tori over local fields*, Amer. J.
Math. 148 (2026), Remark 6.4.6, pp. 1284–1285, to the actual root data.
The character formula combines §3.2, pp. 1240–1241, with the assembly of
χ-data in §6.3, pp. 1281–1282. The final equivalence gives the point-side
calculation in Fintzen–Kaletha, *Supercuspidal representations and types
via double covers and the Fourier–Weil representation*, arXiv:2611.31396v1,
§4.7, p. 66.

Let `F` be a locally compact nontrivially normed field. The inclusion
`i` of the connected reductive group `M` in `G` is defined over `F` and
becomes a Levi inclusion over some extension. Let `S` be a maximal torus
of `M` with inclusion `j`. Use any finite Galois extension `K/F` splitting
`S`, with the extended absolute value. The extension witnessing the Levi
condition may differ from `K`. There is no characteristic restriction.

The conclusion gives maximality in `G` and the signed partition. Write
`A`, `B`, `D` for the data on the three sets
\[
 R(S,M),\qquad R(S,G)\setminus R(S,M),\qquad R(S,G),
\]
respectively. These are `ofRoots`, `ofRootSet` and `ofRoots` with labels
in the same character lattice. Since the labels of `D` are the inclusion,
the label-preserving partition equivalence is unique. Each datum yields a
topological double cover in the sense of `IsDoubleCover`. Write the same
letters with tildes for their groups.

## The quotient and its normalization

On \(X=\widetilde A\times_{S(F)}\widetilde B\) the continuous map
\(m:X\to\widetilde D\) is an open quotient homomorphism over the torus.
It multiplies the two kernel signs. Its kernel is precisely the diagonal
copy of \(\mu_2(\mathbb C)\), which here equals the antidiagonal. This
presents the Baer sum with the quotient topology. For every pair of
continuous genuine characters \(a,b\) there is a unique continuous
genuine \(d\) with
\[
 d(m(x,y))=a(x)b(y).
\]
Indeed this product kills the diagonal and has value \(z\) on \((z,1)\).

Continuous χ-data exist on both parts. For any such families \(\alpha,\beta\),
the statement gives the unique family on the whole character lattice
restricting to them and equal to the constant function one off the roots
of `G` with respect to `S`. This convention lets one use a single function
in both matrix embeddings. The restrictions agree as functions on `Kˣ`,
while the χ-data laws test just the fields of definition. The partition
separates signed orbits, so the union gives continuous χ-data on `D`.
The product above holds for characters given by `HasChiCharacter` for
these three families, by splitting the orbit product and multiplying
the signs. These conditions fix `m` uniquely. For one such pair, the
character on each cover is fixed by its formula on representatives.
The ratio of two outputs over the same point is a kernel sign, and the
genuine character detects it. The same reasoning includes empty parts.

## Removing the internal factor

Assume now that `F` is nonarchimedean and each symmetric internal root
has a shared uniformizer for its pair and index fields. This expresses
unramifiedness of those quadratic extensions. There is no corresponding
hypothesis on `B`. Use the canonical unramified χ-data and character
\(a\) on `A` as in `UnramifiedChiStatement` and Kaletha, Remarks 3.4.10,
3.6.1(1), 3.6.3(3) and 3.6.5, pp. 1247–1251. The unique section \(s\)
on which \(a\) is trivial gives a unique continuous group equivalence
\[
 E:\widetilde B\longrightarrow\widetilde D,\qquad
 E(y)=m(s(p_B(y)),y).
\]
It induces the identity on the torus and on the kernel. The cartesian
square of this lift over the identity gives a continuous inverse. For
arbitrary genuine \(b,d\), the equation \(d\circ E=b\) is equivalent
to the displayed product formula with this \(a\). To recover the product
from the equation, write \(x=z\,s(p_B(y))\) for the unique sign \(z\)
and use \(a(x)=z\).

In particular, when \(b\) is a character pulled back along the lift of
Lemma 6.4.2, evaluating the full character on \(E(y)\) recovers exactly
that pullback. The lift in the lemma starts on \(\widetilde B\). The
identification with \(\widetilde D\) here uses the extra section. This
statement concerns characters and covers and assumes no correspondence
for supercuspidal representations.
