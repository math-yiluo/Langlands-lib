# Regular Levi fibre reduction

`similitudeRegularLeviFibreReduction` proves `SimilitudeRegularLeviFibreReduction`. It applies `similitudeBlockGramRealization` in the base and upper matrix models and supplies both results to `similitudeRegularLeviFibreReductionOfInputs`. The latter chooses a minimal proper standard Levi and uses the two block-diagonal frame constructions to lift the ordinary and twisted rational classes to the corresponding Levis.

The class comparison is the regular case of T. Haines, *The base change fundamental lemma for central elements in parahoric Hecke algebras*, arXiv:0808.3426v3, §§4.1–4.2, pp. 20–21. The block frame construction uses Scharlau, *Quadratic and Hermitian Forms*, Chapter 7, Theorem 9.5, p. 269.
