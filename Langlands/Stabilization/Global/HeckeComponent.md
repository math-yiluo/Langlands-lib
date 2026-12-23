# Restriction to one component of the ordinary discrete trace

Arthur, *The Endoscopic Classification of Representations*, §3.2,
p. 135, passes from a global \(K\)-group to a connected group by zero
extension. `HeckeComponentStatement` states the corresponding restriction
of the trace in the projected Hecke spaces of
`Ordinary.Spectral.DiscreteInduction`. This step precedes stabilization.

## Central data

`HeckeComponent Y X` identifies the group of the untwisted Hecke stage
\(X\) with one component of the ordinary site \(Y\) by an isomorphism over
the number field. The central subgroup and character agree under this
isomorphism. The ordinary trace formula uses a central torus. This
presentation treats the case where that torus realizes the prescribed
central data. The hypothesis `lifts` concerns just test spaces. It asks
that the pullback of each Hecke function, restricted to the height domain
`CentralFibre.domain`, be the central projection of a norm-one Hecke test.
The broader central data of §3.1, p. 122, require a separate comparison
when this presentation is unavailable.

## The trace

`restrict` takes that pullback, `extend` places it in one coordinate of
the adelic tuple and `invariant t` evaluates the ordinary discrete
distribution at radius \(t\) on the tuple. The statement specifies the
chosen coordinate and the vanishing of every other coordinate.
At any radius there is an estimated lift, and every estimated lift gives
the same value. It is the sum over the component's nonzero discrete
coefficients at the given radius with the given central character, each
multiplied by the character evaluated on the lift. Here the projection,
estimates, coefficients and characters are those of
`TraceFormula.Ordinary.DiscreteComponent`.

The last clause allows any prescribed finite set of places. Some
refinement containing it realizes the tuple by extension from that
level, and the same level and test realize the value by `discreteAt`
simultaneously for every radius. This uses the adelic formulation to
keep the auxiliary level independent of the spectral parameter.
