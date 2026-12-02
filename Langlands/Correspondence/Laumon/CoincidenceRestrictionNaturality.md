# Naturality of the coincidence restriction

For a cartesian square \(i_1 \gg \sigma = i_2 \gg \tau\), the exchange
\(Li_1^* R\sigma^! \to Ri_2^! L\tau^*\) in `SectionCoincidenceClass` is natural in the
coefficient complex. The lemma `coincidenceRestriction_naturality` gives the
commuting square for a morphism \(f \colon M \to N\).

The proof transposes both composites along \(Li_1^* \dashv Ri_{1*}\).
Under that adjunction, the exchange is the composite of \(R\sigma^!\) of the
unit of \(L\tau^* \dashv R\tau_*\) with the right-adjoint base change
isomorphism. The naturality equations of the unit and of this isomorphism
identify the two transposes.
