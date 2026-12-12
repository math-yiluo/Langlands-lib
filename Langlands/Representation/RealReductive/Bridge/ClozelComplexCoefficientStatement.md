# A Hilbert realization of the twisted coefficient

`ClozelComplexCoefficientStatement` requires a continuous finite-dimensional
Hilbert representation of `GL_n(ℂ)` for `n ≥ 1` and any decreasing integral
weight `κ`, allowing equal entries. Its irreducible differential has highest
weight `fun b => baseChangeWeight κ (!b)`, with `κ` on the holomorphic factor.
Differentiation is required along every `IsComplexTangent` curve. A bounded
involution intertwines the action with its twist by `σ.inverseUnits`.

This is the coefficient input to `TwistedEulerPoincareValueStatement`,
derived from the tensor model `UnitaryEulerPoincare.tensorRep` and its
matrix intertwiner `twistMatrix`. The character comparison up to sign is the
one used by Clozel (1991), printed p. 125. The choice of Hilbert coordinates
serves to put the tensor model in the domain of the trace formula.
