# Torus isocrystal representatives on geometric cocharacters

Let \(K\) be a separable closure of \(F\), \(N\) a splitting level of
\(S\), and \(L=K^N\). Fix a fundamental coordinate at this level.
`KottwitzTransport.down` takes a geometric cocharacter to its unique
preimage over \(L\) under extension, using `KottwitzFields.split`.
`representative` applies `KottwitzLevel.cocycle` to this preimage.

* `norm_down` identifies the extended finite norm with `cocharacterNorm`.
  Hence `restrict` gives evaluation of the latter norm at the projection
  to level \(N\).
* In characteristic zero `eq_iff` gives equality of classes precisely
  when the difference belongs to the geometric augmentation submodule.
  Indeed extension carries the span of finite action differences onto
  the geometric span, by surjectivity of Galois restriction, bijectivity
  of extension and equivariance. Apply injectivity of extension and the
  finite coinvariant criterion.
* In characteristic zero and given a continuous section of the extension,
  `surj` represents any class whose cocycle restricts to evaluation of
  a cocharacter at this level. This follows from the lifting result at
  the finite field extension and surjectivity of `down`.
* `natural` gives equality of the cocycles after applying a torus morphism
  when both tori split at this level. For the finite cochain, expand the
  tensor sum, evaluate each pure tensor and lift the acting automorphism
  to \(K\). Equivariance of extension and functoriality of evaluation
  identify corresponding terms. The norm factor is functorial by linearity
  and equivariance of the map on cocharacters.

The comparison uses a common level and a common fundamental coordinate.
