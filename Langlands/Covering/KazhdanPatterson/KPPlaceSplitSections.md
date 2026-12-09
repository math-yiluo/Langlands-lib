# Functions on the adelic cover built from one place

Let \(D\) be restricted-product cocycle data (`RestrictedProductCocycleData`),
\(\tilde G\) its adelic cover, \(\tilde G_i\) the local cover at the index \(i\),
\(j_i:\tilde G_i\to\tilde G\) the inclusion (`localEmbedding`) and \(C_i\) the
subgroup of elements of \(\tilde G\) commuting with the image of \(j_i\)
(`localCommutant`). Every element of \(\tilde G\) is \(y\,j_i(k)\) with
\(y\in C_i\) (`exists_eq_localCommutant_mul_localEmbedding`). The module
`KPPlaceSplitSections` uses this splitting to build functions on \(\tilde G\)
from a function on \(\tilde G\) and a function on \(\tilde G_i\), and proves
that, when the two functions transform alike under the centre of
\(\tilde G_i\), the result inherits continuity, finite level and archimedean
smoothness.

## Splittings

- `mem_localCommutant_of_right_eq_one`: an element whose underlying restricted
  family is trivial at \(i\) lies in \(C_i\). *Proof.* Write it as
  \(y\,j_i(x)\) with \(y\in C_i\); then \(x\) lies over \(1\), so it is central
  in \(\tilde G_i\) (`ker_projection_le_center`), and \(j_i(x)\) commutes with
  the image of \(j_i\).
- `coverMap_mul_inv_mulSingle_mem_localCommutant`,
  `coverMap_eq_mul_localEmbedding`: for a restricted family \(b\) of local
  cover elements, the image of \(b\) with its \(i\)-th coordinate removed lies
  in \(C_i\), and the image of \(b\) is that element times \(j_i(b_i)\).
- `splitCommutant`, `splitLocal`: a chosen splitting
  \(g=\mathrm{splitCommutant}(g)\,j_i(\mathrm{splitLocal}(g))\).
- `center_of_mul_localEmbedding_eq`: if \(y\,j_i(k)=y'\,j_i(k')\) with
  \(y,y'\in C_i\), then \(z=kk'^{-1}\) is central in \(\tilde G_i\) and
  \(y'=y\,j_i(z)\). *Proof.* \(j_i(z)=y^{-1}y'\) lies in \(C_i\), so it
  commutes with every \(j_i(x)\), and \(j_i\) is injective.

## The functions `placeSection`

For \(F:\tilde G\to\mathbb C\), \(x_0\in\tilde G_i\) and
\(S:\tilde G_i\to\mathbb C\),
\[
\mathrm{placeSection}\,i\,F\,x_0\,S\,(g)=F\bigl(y\,j_i(x_0)\bigr)\,S(k)
\qquad\text{for the chosen splitting } g=y\,j_i(k).
\]
`IsCentrallyCompatible i F S` says that \(F\) and \(S\) transform alike under
the centre of \(\tilde G_i\): \(F(e\,j_i(z))\,S(k)=F(e)\,S(zk)\) for central
\(z\). Every result below on the values of `placeSection`, apart from
linearity in \(S\), assumes it. Without it the formula depends on the
splitting: for a non-identity central \(z\), the element \(j_i(z)\) is both
\(j_i(z)\cdot j_i(1)\) and \(1\cdot j_i(z)\) with commutant factors
\(j_i(z)\) and \(1\), and these give the values \(F(j_i(z)\,j_i(x_0))\,S(1)\)
and \(F(j_i(x_0))\,S(z)\), which differ in general.

- `placeSection_mul_localEmbedding_eq`: under central compatibility, the value
  at \(y\,j_i(k)\) is \(F(y\,j_i(x_0))\,S(k)\) for every splitting with
  \(y\in C_i\). *Proof.* By `center_of_mul_localEmbedding_eq` the chosen
  splitting is \(y\,j_i(z)\cdot j_i(z^{-1}k)\) with \(z\) central; as \(j_i(z)\)
  commutes with \(j_i(x_0)\), compatibility moves \(z\) from \(F\) to \(S\).
- `placeSection_mul_localEmbedding`: under central compatibility, right
  translation by \(j_i(h)\) is right translation of \(S\) by \(h\).
- `placeSection_mul_eq`: under central compatibility, for \(q=q'\,j_i(q_i)\)
  with \(q'\in C_i\),
  \(\mathrm{placeSection}(qg)=F(q'\,y_g\,j_i(x_0))\,S(q_i k_g)\), where
  \(g=y_g\,j_i(k_g)\) is the chosen splitting. *Proof.* \(qg\) has the
  splitting \((q'y_g)\,j_i(q_ik_g)\) with \(q'y_g\in C_i\); apply
  `placeSection_mul_localEmbedding_eq`.
- `placeSection_add`, `placeSection_smul`: linearity in \(S\) (no hypothesis).

## Topology

The adelic cover carries `adelicTopology`, the quotient topology of the
restricted product of the local covers.

- `continuous_mulSingleMonoidHom`: the inclusion of one factor in the
  restricted product is continuous.
- `eventually_exists_mul_localEmbedding`: for neighbourhoods \(N\) of \(1\) in
  \(\tilde G\) and \(N_i\) of \(1\) in \(\tilde G_i\), every element near \(1\)
  is \(y\,j_i(k)\) with \(y\in N\cap C_i\) and \(k\in N_i\). *Proof.* The set of
  restricted families \(b\) with \(b_i\in N_i\) whose image with the \(i\)-th
  coordinate removed lies in \(N\) is a neighbourhood of \(1\) (continuity of
  evaluation, of `mulSingleMonoidHom` and of the cover map); its image under
  the cover map is a neighbourhood of \(1\) because the cover map is open
  (`coverMap_isOpenQuotientMap`), and the splitting of
  `coverMap_eq_mul_localEmbedding` has the required form.
The three results below assume `IsCentrallyCompatible i F S`; each proof
evaluates `placeSection` at a product \(y\,y'\,j_i(kk')\) by
`placeSection_mul_localEmbedding_eq`. They use two different conditions on
\(S\).

- `continuous_placeSection`: under central compatibility, if \(F\) is
  continuous and \(S\) is locally constant at every point (for each \(k\), the
  equality \(S(kw)=S(k)\) holds for \(w\) in some neighbourhood of \(1\) that
  may depend on \(k\)), then `placeSection` is continuous. At \(g=y\,j_i(k)\)
  and \(w=y'\,j_i(k')\) small as above with \(S(kk')=S(k)\), the value at \(gw\)
  is \(F(y\,j_i(x_0)\,y')\,S(k)\), close to the value at \(g\).
- `placeSection_eventually_mul_eq`: under central compatibility, invariance of
  \(F\) under right translation by small elements of the kernel of a
  homomorphism \(\pi\) killing the image of \(j_i\), together with right
  invariance of \(S\) under one neighbourhood of \(1\) that works at every
  point (\(S(kw)=S(k)\) for all \(k\) and all \(w\) in that neighbourhood),
  gives the same invariance for `placeSection`; this is the form of
  `HasFiniteLevel` with \(\pi\) the archimedean component of the projection.
- `isArchimedeanSmooth_placeSection`: under central compatibility, if the
  elements over archimedean matrices lie in \(C_i\), archimedean smoothness
  passes from \(F\) to `placeSection`: at \(g=y\,j_i(k)\), a smooth slice \(h\)
  of \(F\) at \(y\,j_i(x_0)\) gives the slice \(S(k)\,h\).

## Sources and provenance

The construction is derived. It makes precise, for one place, the passage
between functions on the adelic cover and functions on a local cover that
Kazhdan and Patterson (*Metaplectic forms*, Publ. Math. IHÉS 59, 1984) use in
§II.1 (p. 114) when they write the normalized long intertwining operator on
pure tensors; the adelic cover and the inclusions of the local covers are those
of their §0.2 (pp. 49–51).
