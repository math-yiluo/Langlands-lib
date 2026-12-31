# A maximal torus surjecting on first cohomology of a central quotient

`Langlands.Endoscopy.Rigid.fundamentalTorusH1Surjective` proves
[`FundamentalTorusH1SurjectiveStatement`](FundamentalTorusStatement.md).
This is the existence form of Kottwitz, *Stable trace formula: elliptic
singular terms* (1986), Lemma 10.2, pp. 397–398, applied to
\(\bar G=G/Z\), with the complex case included. It supplies the ordinary
Galois cohomology input to the reduction for Kaletha, *Rigid inner forms
of real and p-adic groups* (2016), Corollary 3.7(2).

The proof first chooses a maximal torus \(j:B\to\bar G\) for which
\(H^1(F,B)\to H^1(F,\bar G)\) is surjective. It then lifts \(B\) to
\(G\). This order keeps the same torus and the same map on cohomology
throughout the construction of the two compatible embeddings.

## Choosing a torus in the quotient

`exists_maximalTorus_surjective_schemeH1Map` works for any connected
reductive group over one of the indicated fields, with separable closure
\(K\). Here it is applied using `hX.reductive_bar`.

* Over a nonarchimedean local field, the
  [elliptic torus argument](FundamentalTorusNonarchimedean.md) constructs
  an elliptic choice and lifts every class via the local invariant.
* For \(F\simeq\mathbb R\), `complexEquiv` identifies \(K\) with
  \(\mathbb C\) compatibly with the field embeddings. Transport of
  dimension gives \([K:F]=2\). The group over the algebraically closed
  field \(K\) is quasi-split, so `exists_quadraticOppositeBorelTorus`
  gives a torus to which the
  [quadratic open cell argument](FundamentalTorusQuadratic.md) applies.
* For \(F\simeq\mathbb C\), choose any maximal torus. Every Galois
  automorphism is the identity by `eq_one_of_complex`, and the cocycle
  equation forces the value there to be \(1\). Thus the constant
  identity torus cocycle maps to any given class.

## Lifting through the central quotient

In characteristic zero, `ReductiveObject.IsValid.exists_torus_over`
uses the central isogeny \(q:G\to\bar G\). The torus lifting theorem
`exists_isogeny_torus_lift` gives a closed torus embedding \(i:S\to G\)
and an isogeny \(r:S\to B\) with \(q\circ i=j\circ r\).
`finiteHomMaximalTorusReflection` gives maximality of \(i\). Centrality
of \(Z\) now factors \(z:Z\to G\) through \(i\) by a map \(z_S:Z\to S\).
The composite is monic, hence so is \(z_S\).

The original \(Z\) is finite. Since \(K\) is algebraically closed, the
finite surjective isogeny \(r\) is surjective on \(K\)-points. For
\(s\in S(K)\), cancelling \(j\) shows that \(r(s)=1\) exactly when
\(q(i(s))=1\). Validity of the original object makes this equivalent
to \(i(s)=z(a)\) for some \(a\in Z(K)\). Cancelling \(i\) gives
\(s=z_S(a)\), and the two commuting squares also give the converse.
This verifies the kernel condition for the torus object.

Finally the proof uses \(Z_S=Z\), the identity isomorphism on \(Z\),
and \(B\) as the quotient torus. The surjectivity already proved for
`schemeH1Map F K j` is precisely the required surjectivity of
`LocalDuality.mapContinuousH1` on classes admitting locally constant
representatives.
