# Labesse's matching of elementary functions on regular stable classes

`UnramifiedSimilitudeRegularElementaryMatchingReduction D` is the implication
from three statements about an unramified similitude datum `D` to
`UnramifiedSimilitudeRegularElementaryMatching D`, Labesse's Proposition 3 on
regular semisimple stable classes. The three statements are:

1. `UnramifiedSimilitudeRegularClassDescription D`, the description of the
   regular ordinary and twisted classes. It includes finite representative
   families for the stable class of `γ` and for the norm fibre of `γ`.
2. `UnramifiedSimilitudeHaarUnimodular D`: the normalized Haar measures of the
   two similitude groups are right invariant.
3. `UnramifiedSimilitudeRegularOrbitalIntegrability D`: the regular ordinary and
   twisted orbit functions of Schwartz–Bruhat functions are integrable for
   compatible quotient measures.

`unramifiedSimilitudeRegularElementaryMatchingReduction` proves the implication.
The proof does not use the two `HasElementaryIwahori` hypotheses of the
conclusion. As in Labesse's proof, only the boundedness criterion for the
elementary parameters enters, through Lemmas 1 and 2 (`leviDescent_base`,
`leviDescent_upper`).

The proof is `regularStableMatching_elementaryFunctions`. Fix a regular
semisimple `γ`. The class description gives the existence of representative
families for the stable class and the norm fibre. Fix such families `rF` and
`rL`, a Haar measure `μ` on the centralizer of `γ`, and conjugators `hF` and
`hL`. The steps are as follows.

- Measures. The centralizer of `γ` is commutative, so `μ` is right invariant.
  The ordinary and twisted centralizers of the representatives are closed
  (`isClosed_normTwistedCentralizer` on the twisted side), and the ambient
  normalized Haar measures are right invariant by the second statement.
  `exists_regularOrbitalMeasures` then supplies compatible quotient measures for
  the transported images of `μ`.
- Integrability. It is the third statement, applied to the regular
  representatives.
- Orbital integrals. `twistedOrbitalIntegral_elementaryFunction` and
  `twistedOrbitalIntegral_twistedElementaryFunction` evaluate each orbital
  integral as the real orbit mass sum of the cosets carrying the class into the
  elementary support (`twistedOrbitalIntegral_elementaryTest`).
- Matching of nonzero terms. A nonzero orbit mass sum comes from a class meeting
  `(K_F ∩ M_F) t`, respectively `(K_L ∩ M_L) u`
  (`exists_levi_of_orbitMassSum_ne_zero_base`,
  `exists_levi_of_orbitMassSum_ne_zero_upper`). Relate an ordinary index `i` and
  a twisted index `j` when the representatives are conjugate to `m₀ t` and
  twisted conjugate to `m₁ u` for some pair satisfying `ElementaryCorrespond`.
  The integral Levi components of a stable conjugate of `γ` have corresponding
  components whose product with `u` is a norm of `γ`
  (`exists_correspond_isNormOf`), and conversely
  (`exists_correspond_isStablyConjugate`). Hence every nonzero term is related
  to a term on the other side. `isTwistedConjugate_iff` makes the relation one
  to one.
- Equal terms. Related terms are equal by `orbitMassSum_eq_of_correspond`, a
  form of `orbitMassSum_eq_of_correspondsThrough`.
- Conclusion. `sum_eq_of_matchingRel` equates the two finite sums.

The module also proves `SimilitudeModel.secondCountableTopology_G`, second
countability of the similitude points, and two facts on orbit mass sums
(`nonempty_of_orbitMassSum_ne_zero`,
`exists_twistedConj_mem_of_orbitMassSum_ne_zero`).

This file proves the implication and not its three hypotheses.

J.-P. Labesse, *Fonctions élémentaires et lemme fondamental pour le changement
de base stable*, Duke Math. J. **61** (1990), §2, printed pp. 521–522, Lemmas 1–2
and Proposition 3 with its proof. `labesse-1990-fonctions-elementaires`, SHA-256
`ed3c59b43f7e2c6f32efe820c599801ee196cd7c699626771216b5e8316eff5f`.
R. E. Kottwitz, *Base change for unit elements of Hecke algebras*, Compositio
Math. **60** (1986), §1, printed pp. 240–241.
`kottwitz-1986-base-change-unit-elements`, SHA-256
`c1fbf6cf746b2d12fd1a0c3e6798f5346faa7d3efbb5dc5e6a8f18fb2376d670`.
