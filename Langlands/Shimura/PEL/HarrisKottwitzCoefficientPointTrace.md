# Traces at geometrically matching points

For an algebraic representation of the rational similitude group after extension to a field $K$, `AlgebraicRepresentation.pointTrace` takes the trace of the action on the coefficient module extended to a field $S$ over $K$. The group point is initially given in the rational group over $S$. The tower comparison puts it in the domain of the representation. `pointTrace_conj` follows by mapping the conjugator into the endomorphism ring and applying invariance of trace.

For a finite dimensional coefficient module, `pointTrace_map` proves compatibility with a further scalar extension to $T$. The proof conjugates the base change of the operator by `actBaseChangeIntertwiner` and uses naturality of `towerPoints` and `LinearMap.trace_baseChange`.

In `trace_actVia_matching`, the local point over $L$ is geometrically conjugate to a rational element. Given $L\to S\to T$ with $T$ algebraically closed, extend the composite to an embedding of the algebraic closure of $L$. This carries the conjugacy to $T$, where the preceding two trace identities identify the image of the local trace with the rational element's character. Similarly, `pointTrace_stable` transfers a conjugacy over the algebraic closure of the rationals to $T$.
