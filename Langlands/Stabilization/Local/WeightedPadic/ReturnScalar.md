# Projected scalarity on the full unitary torus

Fix an intertwiner $T$ from the inducing representation $A$ to an irreducible
admissible unitarizable representation $B$. Denote its pointwise maps on the
two compact pictures by $T_0,T_1$. Choose full continuations $p,p'$ for $A$
and $q,q'$ for $B$, with matching convergence regions for each direction.
Write $P,P'$ for the numerators for $A$, and $d,d'$ for their denominators.
`StandardChart.Return.projected_scalar` proves that for each unitary
unramified parameter $y$ there is a scalar $c_y$ with
\[
 T_0 P'(y) P(y) f = c_y T_0 f
\]
for every compact-picture vector $f$. The formula makes sense even at zeros
of the denominators.

For a regular parameter of $q$, `map_numerator` uses `map_cross` from
`IntertwiningInjective` to give $T_1 P(y)=d(y)q(y)T_0$, where $q(y)$ denotes
the continued operator. The reverse formula uses $q'$. Where both operators
for $B$ are regular and the twisted induction at the source is irreducible,
`composite_scalar` applies `continuedInductionComposite_generic_scalar` to
the singleton parameter set. Composing the two formulas multiplies the
resulting scalar by $d'(y)d(y)$.

The irreducibility factor from `IntertwiningBound` and the two denominators
for $B$ are nonzero regular functions. Their product is nonzero in the
coordinate domain. `dense_unitary_regular_nonzero` gives a dense set on the
full unitary torus where the preceding argument works. For each $f$, applying
any algebraic linear functional to the projected composite numerator gives
a continuous function there and on the entire unitary torus, by polynomial
dependence and continuity of the unitary parameter map.

The elementary lemma `scalar_of_dense` extends the identity. In general,
suppose $g_y(i)$ is weakly continuous in $y$ and proportional to a fixed
family $f(i)$ on a dense set, with one scalar for all $i$ at each point.
If $f(i_0)\ne0$, choose an algebraic functional $l$ taking value one on
$f(i_0)$. Then $l(g_y(i_0))$ supplies a continuous choice of scalar extending
the scalars on the dense set. If $f$ vanishes, use zero. Apply arbitrary
linear functionals to the proposed identity and use closedness of equality
and separation by the algebraic dual. This argument also applies when the
lifted twisted parameters lie entirely in an exceptional locus for generic
irreducibility.
