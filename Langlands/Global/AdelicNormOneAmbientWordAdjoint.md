# Ambient differential words in a fixed split-central character

`normOneAmbientWordAdjoint` proves absolute integrability after arbitrary archimedean derivative words in `NormOneAmbientWordAdjointStatement`. The first form is tempered and the second has all logarithmically weighted `L²` moments on the norm-one quotient. Both forms have the same unitary character of the canonical split centre. Every ambient derivative word transfers to the conjugated side with reversed order and the sign of its length.

A right differential commutes with left translation and preserves this scalar covariance. The two character values cancel in the product of one right derivative with the conjugate of the other. The central product decomposition then identifies the value at an ambient right translate with its value at the norm-one projection of that translate (`exists_normOneProjection_rightTranslate`). This equality allows the projected orbit to be differentiated by differentiating the product along the ambient archimedean curve constructed in `exists_ambientDirectionalCurve`.

For a fixed direction, the derivative of the product is the sum of the products with one extra letter in the first and second factors. The compact-uniform tempered majorant and the weighted `L²` derivative estimate with the opposite logarithmic weight bound both summands by integrable functions. `integral_rightTranslate_derivative_eq_zero` differentiates the integral along the projected orbit, which is constant by norm-one right Haar invariance. Induction over the letters gives the adjoint for a whole word.

This is the integration step for the infinitesimal character comparison in Delorme, *On the spectral theorem of Langlands*, §4.2, proof of (4.6).
