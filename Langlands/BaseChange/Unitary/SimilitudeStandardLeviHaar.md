# Right invariance of standard Levi Haar measures

`UnramifiedSimilitudeStandardLeviHaarUnimodular E` states that the two volume-one left Haar measures of every pair of corresponding standard Levis are right invariant. The upper shape is `E.upperLeviShape P`, and each `leviHaar` uses the intersection of the Levi with its ambient hyperspecial level.

The assertion is the unimodularity input to quotient integration on the two Levis. `HasRegularOrbitalDescent` compares orbital integrals for compatible measures that have already been chosen. Right invariance permits the construction in `compatibleMeasureExists` with these Levi Haar measures and the transported two-sided centralizer Haar measures.

The measure setup follows the descent formula of Clozel, *The fundamental lemma for stable base change*, Duke Math. J. 61 (1990), Lemma 2.12, pp. 267–268, and Haines, *The base change fundamental lemma for central elements in parahoric Hecke algebras*, arXiv:0808.3426v3, §§4.1–4.4, pp. 20–24.
