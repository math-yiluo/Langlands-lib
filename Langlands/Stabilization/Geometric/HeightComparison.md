# Compatibility of p-adic and adelic heights

Arthur, *A stable trace formula III. Proof of the main theorems*,
pp. 8–9, 23–25 and 39–40, uses a global height on a product of
local groups and a projection from local to global Levi heights.
This module identifies the two constructions in the Library at a
finite place, so that the support estimate of `ProjectedHeight` uses
the same normalization as `HeightDomain`.

For a finite place \(v\) and a group scheme \(M\) over the number
field \(F\), `finiteHeight` is the logarithmic height on
\(M_{F_v}(F_v)\) restricted to the characters coming from \(F\).
For affine \(M\), `finiteHeight_eq_characterLog` proves equality with
the adelic character logarithm after changing to the coefficient
model of local points and inserting at \(v\).

The proof first checks compatibility of character evaluation with
base change via `rationalCharacters.characterEval_baseChange`. The
norm of a unit of \(F_v\) agrees with the residue-normalized absolute
value. Indeed the completion valuation agrees with the discrete
valuation used by `CompletionPadic.topologicalData`, and the residue
cardinality equals the absolute ideal norm. The calculation follows
the finite-place norm comparison in
`TraceFormula.CyclicInductionInertSphericalTensorMatching`, using the
valuation and cardinality lemmas directly. Apply `characterNorm_ofPlace`
and `Endoscopy.exp_localHeight`, then take the real logarithm.

`GlobalKGroup.localHeight_eq_finiteHeight` transports the equality
through the specified localization isomorphism of a component. The
coefficient change at a finite place is the identity. At every place,
`GlobalKGroup.continuous_localHeight` follows by composing the
continuous maps to local coefficient points, to adelic points and to
the real character dual. Finally `GlobalKGroup.height_eq_sumHeight`
expresses the product defining the global component height as the
sum of these local heights in additive notation.
