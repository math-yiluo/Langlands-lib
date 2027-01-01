# Laurent expansion at one geometric branch

This is a change of coordinates for the single-branch groups used in
`CurveOrbitCoordinates`. Let $K$ be the finite residue field of the closed
point, $F=K((t))$, $L$ the completed maximal unramified extension, and
$\Omega$ a chosen algebraic closure of $K$. Write $E=\Omega((t))$. Suppose
$G$ is a group scheme over $K[[t]]$ and $i$ identifies $J$ with its generic
fibre, in the direction $J\to G_F$.

`CompletedLoops.exists_expansion` gives a Laurent expansion $e:L\simeq_F E$
preserving the valuation rings in both directions. For this same $e$ and
every lift of geometric Frobenius, the multiplicative equivalence
`branchPoints` from $J_L(L)$ to the loops of $G$ over $\Omega$ carries the
completed action to the map of the loop functor induced by geometric
Frobenius of $\Omega/K$. This is the return action after a full circuit
through the branches at the closed point.

## Construction and proof

First, for any scalar tower $R\to F\to E$ with $F,E$ fields, the point of
$J_E$ gives an $E$-valued point of $J$. Postcompose with $i$ and forget the
generic base coordinate using `Lie.affineBaseChangeEquiv`. Each step is a
multiplicative equivalence. This gives `genericPoints`. Its underlying map
of schemes uses the first pullback projection. Postcomposition commutes
with precomposition, so naturality of the base-change equivalence gives
`genericPoints_conjugate`.

For the Laurent tower, mapping a power series coefficientwise and then
including it in Laurent series gives the same result as extending Laurent
coefficients. This is `Loop.laurentMap_coe` and verifies the scalar tower.
`branchPoints` first transports coefficients by $e$, then uses the preceding
comparison. On an extended $F$-point the first operation just gives extension
to $E$. Thus `branchPoints_extend` computes the underlying scheme map by
precomposing the original point with $\operatorname{Spec} E\to
\operatorname{Spec} F$, applying $i$ and projecting to the model.

The Laurent expansion and the formula for its conjugate action are supplied
by `Ngo.Counting.laurentPicard`. `restrict_frob` checks equality with the
punctured-disc homomorphism coefficient by coefficient, using that the
arithmetic Frobenius is the $|K|$-power map and the geometric one is its
inverse. `rationalTransport_conjugate` and `genericPoints_conjugate` now
give the asserted equivariance. The valuation-ring assertion here concerns
the fields. Identifying a particular integral subgroup of points also
requires information about the model.
