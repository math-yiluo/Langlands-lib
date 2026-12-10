# Away Tate modules in coordinates at the retained places

Fix a natural number \(p\). The prime-to-\(p\) finite adeles
`PrimeToFiniteAdeles p` are a restricted product over the finite places
\(v\) of \(\mathbb Q\) whose ideal does not contain \(p\)
(`PrimeToFinitePlace p`). The prime-to-\(p\) rational Tate modules and the
rational Tate twist, on the other hand, are compared in the Library with
products indexed by the primes \(\ell\) coprime to \(p\) (`AwayPrime p`).
This file puts the two indexings together. To each retained place \(v\) it
attaches the prime \(\ell=\) `placePrime p v` and the \(\ell\)-adic
coordinate of a prime-to-\(p\) rational Tate vector. It then describes the
rational away Tate module and the rational away Tate twist through these
coordinates. All statements are elementary consequences of the comparisons
cited below. The places and the evaluation maps are those of
`Langlands/Global/PrimeToFiniteAdeleCoordinates.lean`.

## Places and primes

- `natCast_not_mem_primesEquiv_symm`: the place of \(\mathbb Q\)
  attached by Mathlib's `Rat.HeightOneSpectrum.primesEquiv` to a prime
  \(\ell\) coprime to \(p\) is retained, that is, its ideal does not
  contain \(p\).
- `placeAwayPrimeEquiv p` is the bijection between the retained places
  and the primes coprime to \(p\), \(v\mapsto\) `placePrime p v`
  (`placeAwayPrimeEquiv_apply_val`).
- `ext_padicEval`: a prime-to-\(p\) finite adele is determined by its
  values `padicEval p v a` in the fields \(\mathbb Q_\ell\).

## Tate modules of commutative group schemes

Let \(G\) be a commutative group object over a scheme \(S\) and \(T\) an
\(S\)-scheme. The namespace `Langlands.GroupScheme.Tate.AwayPlace` proves:

- `tateEval G T p v` is the \(\ell\)-adic projection
  `rationalAwayToPrime` of the rational prime-to-\(p\) Tate module
  `RationalAway G T p` to the rational \(\ell\)-adic Tate module, for
  \(\ell=\) `placePrime p v`.
- `ext_tateEval`: a rational away Tate vector is determined by its
  coordinates at all retained places. This is the injectivity of the
  restricted-product comparison `rationalAwayRestrictedProductEquiv`
  (`Langlands/AbelianScheme/Tate/RestrictedProductComparison.lean`).
- `reindex G T p z` transports a family indexed by the retained places to
  the indexing by `AwayPrime p` (`reindex_apply`).
- `ofTate G T p z hz` assembles a family of rational \(\ell\)-adic Tate
  vectors, lying in the integral image `PrimeAdic.integralImage` at all but
  finitely many places, into a rational away Tate vector, through the
  inverse of `rationalAwayRestrictedProductEquiv`. `tateEval_ofTate` shows
  that its coordinates are the given family, and
  `eventually_tateEval_mem` shows that the coordinates of every rational
  away Tate vector are integral at all but finitely many places.
- `tateEval_primeToFiniteAdeleAction`: for \(p\neq 0\) and a
  prime-to-\(p\) comparison `hAway` between the rational profinite integers
  and the finite adeles, the coordinate at \(v\) of
  `primeToFiniteAdeleAction G T hAway a x` is `padicEval p v a` times the
  coordinate of \(x\). The proof combines the scalar compatibility
  `rationalAwayToPrime_scalarAction`
  (`Langlands/AbelianScheme/Tate/RationalPrimeScalars.lean`) with the
  identification `rationalToPadic_rationalEquiv_symm` of the two
  \(\ell\)-adic evaluations of a finite adele.

For abelian schemes, `Langlands.AbelianScheme.Tate.AwayPlace.tateEval_homMap`
shows that the coordinates commute with the action of rational
homomorphisms, by `PrimeComparison.rationalToPrime_homMap`.

## The Tate twist

Let \(R\) be a commutative ring. The namespace
`Langlands.TateTwist.AwayPlace` treats the rational away Tate twist
`RationalAway R p`, that is \(\mathbb Q\otimes_{\mathbb Z}\) the inverse
limit of the roots of unity of order prime to \(p\).

- `twistEval R p v` is its \(\ell\)-adic projection `rationalAwayToPrime`;
  `twistEval_tmul` computes it on pure tensors, and
  `twistEval_primeToFiniteAdeleAction` is the semilinearity for the
  prime-to-\(p\) finite-adelic action, as for Tate modules (with
  `Langlands/AbelianScheme/Tate/TwistRationalPrimeScalars.lean`).
- `exists_inv_natCast_tmul`: every element of
  \(\mathbb Q\otimes_{\mathbb Z}M\), for an abelian group \(M\), has the form
  \(N^{-1}\otimes z\) with \(N\) a positive integer and \(z\in M\).

The remaining results take a family `b` of trivializations
\(b_v:\mathbb Z_\ell\cong\) `TateTwist.Integral R ℓ` of the integral
\(\ell\)-adic Tate twists, one at each retained place \(v\) with
\(\ell=\) `placePrime p v`. Such trivializations exist, for instance, when
\(R\) is a separably closed field in which no prime \(\ell\) coprime to
\(p\) vanishes, by the rank-one theorem `integralRankOne`
(`Langlands/AbelianScheme/Tate/TwistRankProof.lean`).

- `generator b` is the integral away twist vector whose \(\ell\)-adic
  component is \(b_v(1)\) at every place. It is obtained from the
  isomorphism of the integral away twist with the product of the integral
  \(\ell\)-adic twists, `awayPrimeProductComparison`
  (`Langlands/AbelianScheme/Tate/TwistPrimeComparisonProof.lean`);
  `awayToPrime_generator` records its components.
- `toRational_eq` and `twistEval_generator` express the rational
  \(\ell\)-adic image of \(b_v(c)\) and the coordinate of
  \(1\otimes\) `generator b` through `primeTwistTrivialization`, the
  scalar extension of \(b_v\) to \(\mathbb Q_\ell\).
- `ext_twistEval`: an element of the rational away twist is determined by
  its coordinates at all retained places. Write the difference of two such
  elements as \(N^{-1}\otimes z\). Each \(\ell\)-adic component of \(z\) is
  then a torsion element of the free rank-one \(\mathbb Z_\ell\)-module
  \(b_v(\mathbb Z_\ell)\), hence zero, and the product comparison gives
  \(z=0\).
- `twistTrivializationMap b hAway` sends a prime-to-\(p\) finite adele
  \(a\) to \(a\cdot(1\otimes\) `generator b`\()\).
  `twistEval_twistTrivializationMap`: its coordinate at \(v\) is the image
  of `padicEval p v a` under `primeTwistTrivialization`.
  `twistTrivializationMap_bijective`: the map is bijective. Injectivity
  follows from `ext_padicEval`. For surjectivity write an element as
  \(N^{-1}\otimes z\). The coordinates of the integral vector \(z\) in the
  bases \(b_v\) form an integral adele \(a'\), and \(N^{-1}a'\) is a
  preimage, by `ext_twistEval`.
- `twistTrivialization b hp hAway` is the resulting isomorphism of
  modules over the prime-to-\(p\) finite adeles between
  `PrimeToFiniteAdeles p` and the rational away twist, for the module
  structure `primeToFiniteAdeleModule R hAway`.
  `twistEval_twistTrivialization` gives its coordinates.
