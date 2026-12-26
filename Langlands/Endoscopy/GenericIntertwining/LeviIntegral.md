# The same-Levi integral on the Weyl convergence domain

For the nonarchimedean reduction of AGIKMS v3, §§1.7–1.8 and 2.1–2.3, the same-Levi operator associated with a Weyl integral can be constructed before normalization. This is the change of variables underlying the Weyl decomposition of §A.6.

For a lift \(w\) from \(D\) to \(E\), `Lift.toLeviIntegral` applies inverse left translation to the output. Its target parabolic is \(w^{-1}Ew\), with the original Levi. Evaluation at \(g\) is evaluation of the Weyl output at \(wg\). In `realizes_toLeviIntegral` the integrand is pulled back through the quotient map induced by conjugation. On representatives the two translations cancel. For each smooth dual functional, preservation of measure gives integrability and the change of variables in the scalar integral. For a smooth representation of a closed Levi, `realizes_iff_toLeviIntegral` proves uniqueness by applying `weylDecomposition` and cancelling left translation.

In the rational compact model, `IntegralFamily.exists_levi_integral` takes the measure supplied by the counted chart in `LeviMass`. Its right invariance and compact mass identify the pushforward with the Weyl measure via `QuotientMass.of_levi` and `integrates_iff_realizes`. One such measure works on the entire initial set, for all inputs and evaluation points.

`presentation_of_entry` applies to a meromorphic same-Levi family containing this operator on the nonempty open initial set. Accumulation follows at any point of that set, giving the required presentation. This last construction assumes the family and the identification of its entry on the initial set. The earlier construction of the integral there is independent of them.
