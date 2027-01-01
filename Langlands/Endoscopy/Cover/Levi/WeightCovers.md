# The same Levi cover from Weyl orbits and central weights

`LeviWeightCoversStatement` gives the point and character comparison of
T. Kaletha, *On L-embeddings and double covers of tori over local fields*,
Amer. J. Math. 148 (2026), Fact 6.1.7, p. 1280, and the opening of §6.4,
p. 1283. It includes the compatibility of the two constructions of the
map in Lemma 6.4.2 as a derived conclusion.

## Two finite signed sets

Take a twisted Levi inclusion \(i:M\to G\) over a locally compact
nontrivially normed field \(F\), a largest central subtorus \(z:Z\to M\),
an abelianization \(q:M\to A\) and a maximal torus \(j:S\to M\).
Use a common normed finite Galois extension \(K/F\) splitting \(S\).
Given the signed Galois root set structure on the complementary roots,
write \(C\) for their datum on \(S\). The statement supplies both of
the following data on \(A\).

* \(D\) is indexed by actual Weyl orbits of complementary roots. The
  projection \(\pi\) has those orbits as its fibres and the corresponding
  labels pull back to the orbit sums.
* \(E\) is indexed by the nonzero central weights of the ambient group.
  For a weight \(\beta\) the label pulls back to \(n_\beta\beta\) on \(Z\),
  where \(n_\beta\) is the dimension of the weight space in the ambient
  Lie algebra. This is the normalization of Lemma 6.1.6, p. 1279.

For every factorization \(t:Z\to S\) of \(z\) through \(j\) and every
such choice of data, restriction gives a unique signed reduction \(r\)
with \(r(\pi(\alpha))=t^*\alpha\) and the properties below. The reduction
is over the identity of \(A\), so the label of a weight is the sum of
the orbit labels over it. The composite \(r\pi\) is a reduction over
\(qj\). The construction permits several distinct orbits over one weight.

## Point and character formulas

Both data give topological double covers of \(A(F)\) with the character
formulas of §3.2. Continuous χ-data for \(E\) exist. There is a unique
multiplicative homeomorphism \(g:D_\pm\to E_\pm\) satisfying the reduction
lift law of Construction 5.4.3, p. 1266. This law records the sign, the
projection and the signed coordinate formula for every compatible choice
of representatives. For every continuous χ-datum on \(E\), inflation
along \(r\) gives continuous χ-data on \(D\). Pulling back the associated
genuine character by \(g\) gives the genuine character of the inflation,
as in Proposition 5.4.6(1), pp. 1267–1268.

The projections \(\pi\) and \(r\pi\) determine unique continuous reduction
lifts \(f:C_\pm\to D_\pm\) and \(h:C_\pm\to E_\pm\) over \(qj\).
The comparison on the pullbacks of Definition 6.4.1(1) is the unique
multiplicative homeomorphism with the stated properties. It sends
\((d,m)\) to \((g(d),m)\), preserves the kernel signs and carries the
splitting over \(\ker q(F)\) to the corresponding splitting. For every
pair of these lifts, \(g(f(x))=h(x)\), and the comparison takes the
lift of \(x\) to the first Levi cover to its lift to the second.
The origin of this compatibility is the norm tower formula in the
inflation of χ-data (Definition 5.3.5, p. 1265), applied to the forward
maps of Proposition 5.5.1, p. 1274. Equality on the projection and on
one genuine character determines a point in a double cover.

The statement concerns the complementary-root cover of \(S(F)\). The
full torus cover and the dual pushout require separate comparisons.
