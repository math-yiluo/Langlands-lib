# Integrated ordinary columns and full height fibres

This is a conditional reduction for the finite unitary part of the
comparison in Arthur, *A stable trace formula I*, §3, pp. 38–39 and
§6, pp. 88–89, especially (6.6).

An `IntegratedColumn` is an ordinary column of the inducing orbital
tensor whose height integral is the specified finite linear combination
of ordinary characters. Integrability is part of the condition. `row`
uses the local stable expansion of `HeightCuts` and integrates its
finite sum. Only columns with nonzero product entry require a comparison.
The other weighted summands are identically zero. `identify` uses
interpolation on the mixed pairs to recover every coefficient of the
branch from the integrated columns.

`FullColumn` is a sufficient condition at individual heights. It compares
the local column almost everywhere with the proposed combination of
operator traces on the translated height kernel. The test restricted to
this fibre is the entire compactly supported triple convolution before
central projection. `integrated_of_full` applies `trace_pair` to each
class in the support and interchanges a finite sum with the integral.
Thus no equality of heights of the three convolution factors is needed.

`identify_full` uses the ordinary mixed level model, the measured
section, supported local rows and `HeightCuts`. It concludes that the
compound coefficients are the assembly of the tuple rows, to which
`recover_columns` and `vanish_columns` apply. The local compatibility
in `HeightCuts` and the ordinary fibre comparisons remain hypotheses.
