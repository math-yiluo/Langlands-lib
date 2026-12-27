# Degree of the discriminant divisor on the diagonal quotient

Write $A$ for the deck invariant ring of the first chart and $t$ for its
parameter. Define the projection degree $e$ by
$e=\dim_k A/(t)$. The parameter map is finite and injective, so this is
the dimension of a fibre with multiplicities. For the full ambient
discriminant $D$ of a tuple of sections of parameter degree $m$, assuming
$D\ne 0$ on this chart, `lowerDiscriminant_colength` proves
\[
  \dim_k A/(D) = m e\, |\Phi|.
\]
Here $\Phi$ is the set of absolute ambient roots. The formula does not
require that the discriminant have simple zeros.

`glues_aeval` checks how weighted polynomial substitution transforms on
the overlap. Each monomial of weight $d$ contributes a transition factor
with exponent $m d$ because the $i$-th coordinate has degree $m w_i$.
Additivity extends the calculation to the polynomial. Apply this to the
ambient discriminant of weight $|\Phi|$.

The two invariant rings embed in the same fraction field via `otherBase`.
Their parameter maps agree on constants and have reciprocal parameters.
The open conditions on the opposite marked fibre imply that no maximal
ideal contains both the discriminant there and the opposite parameter,
so the two are coprime. Now `ReciprocalNorm.colength` applied to these
charts gives the dimension formula.
