# Power-centre equivariance at a finite place for the realizations of \(V_0(\omega_v)\)

The module `KPRankTwoThetaPlaceEquivariance` belongs to the local part of Kazhdan–Patterson
Theorem II.3.1 b) (*Metaplectic forms*, pp. 130–131) at a finite place \(v\) of \(S\). In the
source, the space \(V_\theta\) spanned by the residues \(\theta f\) is, at a finite place \(v\),
isotypic of type \(V_0(\omega_v)\) under right translation (Theorem II.2.1, stated in the Library
as `KPThetaFiniteComponentStatement`). The Jacquet module of \(V_0(\omega_v)\) is the
one-dimensional character \({}^{w_0}\omega_v\,\delta_B^{1/2}\) of the centre of the covered
torus (Theorem I.2.9 e)). This module combines these two facts with
`exists_pos_borelWhittakerCoefficient_mul_powerCenter_of_isotypic` (module
`KPRankTwoIsotypicWhittakerEquivariance`). It proves that the Whittaker coefficients of the
functions of an isotypic space transform under \(j_v(z)\), for \(z\) in the power centre at
\(v\), by \({}^{w_0}\omega(j_v z)\,\delta_B^{1/2}(j_v z)\).

Throughout, \(D_0\) is the adelic cover `WeilHilbertSymbol.kpNumberFieldAdelicCocycleData`
built with the Hilbert symbol of Kazhdan and Patterson, \(\sigma_v\) is the local cocycle
`WeilHilbertSymbol.kpFinitePlaceLocalCocycle` at a finite place \(v\), and
\(j_v\) is the embedding `WeilHilbertSymbol.kpFinitePlaceAdelicEmbedding` of the local cover
into the adelic cover. The first three declarations are stated for \(\mathrm{GL}_{r+1}\) (the
definition for \(\mathrm{GL}_r\)); the last one is stated for \(\mathrm{GL}_2\).

## Results

* `nonempty_kpNormalizedJacquet_kpPrincipalSeriesIntertwinerImage_iso`: let \(\omega\) be an
  exceptional character of `kpPowerCenterPreimage D₀ c` (`IsKPAdelicExceptionalCharacter`).
  Let \(P\) be inducing data for the local cover with the character
  `kpFinitePlaceCoefficientCharacter` on the coefficients, whose central character agrees with
  \(\omega\) through \(j_v\) wherever \(j_v z\) lies in `kpPowerCenterPreimage D₀ c`. Let \(g\)
  lie over the longest permutation, \(\mu\) be a Haar measure on the lifted radical intersection
  and \(I\) be an intertwiner given by the standard intertwining integral for \(\mu\)
  (`HasKPIntertwiningIntegral`). Then the normalized Borel Jacquet module
  (`kpNormalizedJacquet`) of the image of \(I\) is isomorphic to the torus representation of the
  Weyl-twisted inducing data `P.weylTwist hg`.
* `IsKPFinitePlaceExceptionalIsotypic hζ c hc ρ hJ s hs ε hε ω v W'`: the proposition that a
  space \(W'\) of functions on the adelic cover is isotypic of type the image of \(I\) under
  right translation through \(j_v\) (`IsRightTranslationIsotypic`). It must hold for all local
  splitting data \(D_v\) whose topology makes `WeilHilbertSymbol.kpFinitePlaceCoverEquiv` a
  homeomorphism, all inducing data \(P\) as above, all \(g\) over the longest permutation, all
  Haar measures \(\mu\) and all intertwiners \(I\) given by the standard integral. This is the
  finite-place clause of `KPThetaFiniteComponentProperties` (Theorem II.2.1), with the span of
  the residues replaced by an arbitrary space \(W'\).
* `exists_kpFinitePlaceExceptionalRealization_of_isotypic`: let \(\omega\) be a continuous
  exceptional character of `kpPowerCenterPreimage D₀ c` equal to \(\varepsilon\) on the
  coefficients. Let \(v\) be a finite place at which the projection of the local cover is a local
  homeomorphism, and let \(W'\) satisfy `IsKPFinitePlaceExceptionalIsotypic` at \(v\). Then there
  are splitting data \(D_v\), inducing data \(Q\) and a genuine smooth representation \(V\) of the
  local cover with three properties:
  1. the central character of \(Q\) is \({}^{w_0}\omega\) through \(j_v\), where
     \({}^{w_0}\omega\) is `kpEisensteinWeylCharacter` at the longest permutation `Fin.revPerm`;
  2. the normalized Borel Jacquet module of \(V\) is isomorphic to the torus representation of
     \(Q\);
  3. \(W'\) is isotypic of type \(V\) under right translation through \(j_v\).
* `exists_pos_borelWhittakerCoefficient_mul_kpFinitePlaceAdelicEmbedding` (rank two): let
  \(\omega\) and \(v\) be as before, with the projections of all local covers local
  homeomorphisms. Let \(U\) be a family of unipotent lifts and \(\psi\) a continuous additive
  character of the adeles, trivial on \(K\). Let \(W'\) be a space of continuous functions on the
  adelic cover, left invariant under the lift \(\sigma\) of the rational points
  (`continuousRationalInvariantFunctions`), satisfying `IsKPFinitePlaceExceptionalIsotypic` at
  \(v\). Then for every \(\varphi\in W'\) there is \(c_0>0\) with the following property. Let
  \(z\) be in the centre of the covered torus at \(v\), lying over the diagonal matrix \(t^n\)
  for some \(t\) (`torusUnits`), with \(j_v z\) in `kpPowerCenterPreimage D₀ c`. Let \(h\) have
  diagonal projection. Write \(N_v(h)\) for the absolute value at \(v\) of the ratio
  \(a_v/b_v\) of the diagonal entries of the projection of \(h\). If \(N_v(h)\le c_0\) and
  \(N_v(h\,j_v z)\le c_0\), then
  \[ W\varphi(h\,j_v z) = {}^{w_0}\omega(j_v z)\,\delta_B^{1/2}(j_v z)\,W\varphi(h), \]
  where \(W\) is the Whittaker coefficient `borelWhittakerCoefficient` for \(U\) and \(\psi\),
  and \(\delta_B^{1/2}\) is `borelHalfModulus`.

## Proof

For the first statement, the central character of \(P\) is exceptional
(`kpExceptionalLocalComponent`). Theorem I.2.9 of Kazhdan and Patterson, in the Library as
`kpExceptionalImage`, applies at the local cover \(\sigma_v\). Its local Hilbert-symbol
hypotheses are `kpFinitePlaceLocalCocycle_diagonal`, `kpFinitePlace_rootsOfUnity_pow` and
`WeilHilbertSymbol.kpFinitePlaceKernelCharacter_defect`. Its part e) gives the isomorphism of the
Jacquet module of the image of \(I\) with the torus representation of the Weyl twist.

For the realization statement, `kpFinitePlaceIrreducibleRealization_of_exceptional` provides
\(D_v\), \(P\), \(g\), \(\mu\) and \(I\), with \(D_v\) making the cover equivalence a
homeomorphism. Take \(Q\) to be the Weyl twist of \(P\) and \(V\) the image of \(I\). The first
statement gives the Jacquet isomorphism, and the hypothesis on \(W'\) gives the isotypy. The
central character of the Weyl twist is `kpWeylTwist` of the central character of \(P\)
(`KPPrincipalSeriesCharacter.centralCharacter_weylTwist`). By
`kpWeylTwist_eq_conjugateCharacter_kpFinitePlaceAdelicEmbedding` it is the conjugate character
\({}^{w_0}\omega\) through \(j_v\); `isConjugateCharacter_iff_kpEisensteinWeylCharacter`
identifies that conjugate with `kpEisensteinWeylCharacter`. The realization's intertwiner and
measure are elaborated in another module. Lean accepts them as arguments here only when the
argument types are compared at reducible transparency (`with_reducible`), as in the proof of
`kpFinitePlaceIrreducibleRealization_of_exceptional`.

For the rank-two statement, the realization statement at \(r=1\) gives \(D_v\), \(Q\), \(V\),
the Jacquet isomorphism \(e\) and the isotypy of \(W'\). Two facts about \(j_v\) follow.
1. \(j_v\) sends the lifted unipotent radical `kpBorelRadical` to unipotent lifts of single-place
   adeles: `exists_kpFinitePlaceAdelicEmbedding_eq_of_mem_kpBorelRadical` (module
   `KPRankTwoRadicalWhittakerInvariance`).
2. \(j_v\) sends the covered torus to elements with diagonal projection:
   `WeilHilbertSymbol.kpNumberFieldAdelicProjection_kpFinitePlaceAdelicEmbedding` with
   `mem_leviPreimage_singletons_iff`.

The adelic cover is a topological group (`adelic_isTopologicalGroup`), and its unipotent
splitting is continuous (`continuous_borelUnipotentSplitting`). With these,
`exists_pos_borelWhittakerCoefficient_mul_powerCenter_of_isotypic` gives \(c_0\) and the
identity with the factor \(Q.\mathrm{centralCharacter}(z)\cdot\delta_B^{1/2}(z)\), where the
second factor is the local half modulus `kpBorelHalfModulus`. The realization statement turns
the first factor into \({}^{w_0}\omega(j_v z)\). `kpBorelHalfModulus_eq_borelHalfModulus` turns
the second into the adelic `borelHalfModulus` of \(j_v z\).
