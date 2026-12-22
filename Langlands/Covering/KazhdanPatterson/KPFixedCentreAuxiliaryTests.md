# Auxiliary comparison pairs for fixed-level selection

Work over a characteristic-zero nonarchimedean local field with a primitive $n$th root of unity and a KP cover of positive rank in the Steinberg realization with the specified defect and Hilbert pairing convention. Fix a character lift with unitary full covered central character.

## The supercuspidal place

`IsKPCharacterLiftWithCentre.selectingComparison` assumes the torus formula, supercuspidality of the ordinary representation, an ordinary scalar character with open kernel, and the compatibility equations on coefficients and scalar powers. For the prescribed scalar, covered central and ordinary group Haar measures it supplies a comparison pair with nonzero ordinary trace and a covering central average equal to an inverse coefficient of the lift. The second auxiliary flag must be false.

The proof transports the scalar character to the ordinary centre. Scalar power compatibility gives unitarity and triviality on scalar roots of unity. The lift is quasicuspidal by `IsKPCharacterLift.quasicuspidal`. Apply `exists_selectingWindowPair` using the image of scalar Haar on the ordinary centre. Then `IsKPCuspWindowPair.comparison` gives simultaneous central matching, preserving the ordinary test and the prescribed covering central average.

## The elliptic place

`IsKPEllipticPeriodTest` describes a translated compact open subgroup indicator whose coset has an elliptic period. `IsKPCharacterLiftWithCentre.periodicComparison` assumes an essentially square-integrable ordinary representation and the power comparison tests for the indicated central measures. With the first auxiliary flag false it gives a comparison pair with nonzero ordinary trace whose covering test is of this periodic form.

Use `exists_kpEllipticIndicatorPair` for the singleton family to detect the covering character on the elliptic power locus. The resulting star value supplies a detecting periodic coset by `exists_kpEllipticPeriod_of_star`. Its exponent-one support property permits the regular power comparison. The trace identity for the star pullback forces nonzero ordinary trace, which persists under change to the given ordinary Haar measure by Haar scaling.
