# Proof of the scalar transition at the mixed packet

The theorem `mixedCase` proves `MixedCaseStatement`. The witness for
`StarPacketMixed R c.X` is the smaller data in the hypotheses: the
presentation `p`, its counts `N`, the marked occurrence `j`, the star
data `D'` with key data `T` and maps `M`. The hypotheses give `StarAt`,
the specialization and the commuting main diagram.
`MixedActionStatement`, applied to the action data `A`, gives
`R.Acts p N`. Two conditions remain: the inducing degree drops strictly,
and `D'.Equation` implies `c.X.D.Equation`.

## The degree drop

Let `D` be the block replacement `MixedShift.replacement c.X C dual hρ hg`.
`CaseC` gives `1 < C.m`, so the bottom block `(C.ρ, C.d)` has
multiplicity `(C.m - 2) + 2`. This is the multiplicity hypothesis of
`MixedReplacementStatement` for `D`. Its other hypotheses come from three
sources:

- the chain `C`: `2 ≤ C.d ≤ C.t`, equal parity, and the top block in the
  parameter;
- positivity of the block lengths in `c.blocks`;
- the hypothesis that `dual` fixes every block of `c.X.φ₀`.

The bottom block lies in `c.X.φ₀`, so its dimension is positive and the
dropped degree is positive. `MixedReplacementStatement` then writes the
original degree as the degree of the residual blocks plus this positive
dropped degree. The hypothesis on `p.residual.G.degree`, the field
`T.degree₀` and `c.X.degree` turn this into `D'.factors.n < c.X.D.factors.n`.

## The scalar equations

Two equalities hold in both branches. `T.adim`, `c.T.adim` and the
hypothesis `p.gl T.j = c.pres.gl c.T.j` show that `D'.b` and `c.X.D.b`
are both the Arthur dimension of the same GL block. The two residual
members agree and their marked generators are heterogeneously equal, so
`D'.residualValue = c.X.D.residualValue`.

**Same type.** Suppose the GL block of `c` has a good type. Then the
hypothesis supplies `MixedCase.Same` data `U`. `MixedSplitStatement`,
applied to its hatted split, normalizations and identifications, gives
an inner summand. `A.J.ambient` sends the chosen ambient label to the
head `A.V.quotient` of the corresponding inner occurrence. The
diagonal-corrected mixed cross ratio extends at zero to a quotient: the
sign of `N.matchOcc j` at `p.component p.flipAll` over the sign of the
inner occurrence at the projected component `A.U.erase U.s`. By the
first part of `StarSummandStatement` and `StarAt`, the numerator is
`D'.ambientValue`. By `A.paired` every sign at the key `x` is `1` or
`-1`, so the square of the numerator is `1`. `U.erase`,
`U.values` and `U.identify` rewrite the denominator as the generator
value `U.M.value` of the tempered label in `MixedShift.Data`. `U.M.dual`
equals `dual`, so the diagonal correction equals `U.M.rankSign`. The
second part of `MixedShiftStatement` then gives
`D'.Equation → c.X.D.Equation`.

**Other type.** Suppose the GL block does not have a good type. The block
and its type test are the same at the smaller key, so the type is not
good there either. In both cases `starGenerator` returns `none`. Transport
along the ambient member identifications in `c.T` and `T` gives
`c.X.D.su = none` and `D'.su = none`. Suppose the GL Weil label equals
`C.ρ`. Then the bottom block `(C.ρ, C.d)` lies in `c.X.φ₀`. The parity
field of `c.blocks` would make the type good if the GL length and `C.d`
had equal parity. Hence `c.X.D.b % 2 ≠ C.d % 2`. The last part of
`MixedOppositeStatement` then gives `D'.Equation → c.X.D.Equation`
without a hatted operator comparison.
