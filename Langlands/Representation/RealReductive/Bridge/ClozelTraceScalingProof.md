# Proof of trace scaling

`clozelTraceScaling` proves `ClozelTraceScalingStatement`. Given the trace-class
operator `T` in `HasTrace`, use `(a * b) • T` for the scaled inputs. The lemmas
`isTraceClass_smul` and `operatorTrace_smul` give the trace-class property and
trace. Complex linearity of the action and commutativity of the scalars place
`a * b` outside the original integrand. Integrability is preserved by scalar
multiplication, and `integral_smul` identifies the new integral on each vector.

This explains the two scalar factors in applying the Lefschetz trace formula
of Clozel–Labesse (1999), Appendix A, printed p. 120, to rescaled data.
