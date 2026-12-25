# Trace parameters and Jordan factors

For each representation, `trace_extension` identifies the image of the
trace under a field embedding with the trace of the extended point in
the base changed representation. It uses `rationalMatrix_baseChangeSectionHom`
and the finite sum formula for trace. Over the algebraic closure the
conjugator supplied by `geometricConjugate` now gives an ordinary matrix
conjugation. Invariance of trace and injectivity of the field embedding
give equality over the original field.

Write $x=su$ with $u$ unipotent and commuting with $s$. In each
representation, the difference of the two matrices for $x$ and $s$ is
$\rho(s)(\rho(u)-1)$. The second factor is nilpotent and commutes with
the first, so this product is nilpotent. Its trace is therefore zero.

Continuity follows coordinatewise from the finite sum of the diagonal
entries using `continuous_rationalMatrix_entry`. Rational conjugation
invariance uses the same trace identity directly. A common kernel element
acts by the identity matrix in every coordinate.
