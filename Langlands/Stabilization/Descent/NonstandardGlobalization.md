# Globalization over the additional places

Mœglin–Waldspurger, vol. 2, VII.9.2–4, pp. 924–928, combine the weighted
comparison on a simply connected cover with Levi descent and the
splitting of stable weighted values over a finite set of places.
`NonstandardGlobalizationStatement` gives this argument in tensor and
orbital coordinates, starting from the regular Lie identities.

Let \(U\) index the places, \(R,R'\) the two finite sets of Levi tuples,
and \(e:R\simeq R'\) the correspondence. Write \(N\) for a clearing of
the global coroot scales. For each \(k\in R\), a `Square` from
`NonstandardProducts` gives the fixed centres, local clearings \(P_{ki}\),
commuting maps with the common multiplier, a surjectivity and finite
kernel hypothesis on the second vertical map, and a common determinant.
Use the two `Splits` expansions with coefficients `first` and `second`
of these squares, reindexed by \(e\) for the second expansion.

`LocalTerm` supplies the geometry for the pair \((k,i)\).

* On the covers it specifies a Levi pair and matching of simple coroots,
  a local field of characteristic zero and residue characteristic greater
  than five, paired Lie evaluations, and the exponential, transfer and
  central shift hypotheses of `NonstandardWeightedLocal`. The support on
  the first cover is the class filter at a chosen origin in the region
  of semisimple classes.
* Two instances of `LeviCover` and a square on germs as in
  `NonstandardLevi` relate these towers to the Levi towers.
  The maps `fst` and `snd` represent the local distribution spaces.
  The first has the prescribed support, dual transfer realizes \(j_i\),
  and evaluation at the indicated Levi nodes gives the two local forms.
* The omitted coroot orbits of the local centre data and the matched
  cover correspond with equal scales. This allows different orbit
  labellings and choices of clearing.

The weighted fundamental lemma input at every pair is
`Langlands.Endoscopy.Weighted.PairedRegularIdentity`, the regular Lie
statement from `Endoscopy.Weighted`. Under these hypotheses the local
forms satisfy
\[
 s_{ki}(\delta)=c(P_{ki})\,s'_{e(k)i}(j_i\delta),
\]
and on the entire tensor product the two split forms satisfy
\[
 f(\delta)=c(N)\,f'\bigl((\bigotimes_i j_i)\delta\bigr).
\]
Here \(c\) denotes the normalized kernel cardinality. The construction
of the geometric data, the regular Lie identities and the two splitting
expansions are inputs to this implication.
