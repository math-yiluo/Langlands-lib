# Generators and the differential of a tensor of two totals

Let \(K\) and \(L\) be double complexes of \(R\)-modules indexed by
\(\mathbb N\times\mathbb N\) with cohomological differentials in both
directions. Write \(\operatorname{Tot}K\) and \(\operatorname{Tot}L\) for
their total complexes (Mathlib's `HomologicalComplex₂.total`, with the sign
\((-1)^p\) on the second differential of the summand \(K^{p,a}\)).

- `tensorOfTotals K L` is the cochain tensor complex
  \(\operatorname{Tot}K\otimes\operatorname{Tot}L\), formed with Mathlib's
  `mapBifunctor` of the tensor bifunctor. Its degree-\(n\) term is the direct
  sum of \((\operatorname{Tot}K)^i\otimes(\operatorname{Tot}L)^j\) over
  \(i+j=n\), and its differential is
  \(d(u\otimes v)=du\otimes v+(-1)^i\,u\otimes dv\) for \(u\) of degree \(i\).
- `tensorTotalInclusion K L p q a b n h x y`, for \(p+a+(q+b)=n\), is the
  element \(x\otimes y\) of degree \(n\) obtained from \(x\in K^{p,a}\) and
  \(y\in L^{q,b}\) by including each in its total complex and then the
  tensor of the two summands in the tensor complex.

`tensorOfTotals_hom_ext` states that two linear maps out of the degree-\(n\)
term of the tensor complex are equal when they agree on all elements
`tensorTotalInclusion K L p q a b n h x y`. The proof applies the
extensionality of maps out of the coproducts defining the tensor complex
and the two totals, and of maps out of a tensor product of modules.

`tensorTotalInclusion_d` computes the differential on such a generator as
the four-term sum
\[
d(x\otimes y)=d_Kx\otimes y+(-1)^p\,\delta_Kx\otimes y
+(-1)^{p+a}\,x\otimes d_Ly+(-1)^{p+a+q}\,x\otimes\delta_Ly,
\]
where \(d_K\colon K^{p,a}\to K^{p+1,a}\) and \(\delta_K\colon K^{p,a}\to
K^{p,a+1}\) are the two differentials of \(K\), and similarly for \(L\).
The tensor differential gives the sign \((-1)^{p+a}\) for passing the total
degree of the first factor. The total differential of each factor gives the
sign \((-1)^p\) or \((-1)^q\) on its second direction.
