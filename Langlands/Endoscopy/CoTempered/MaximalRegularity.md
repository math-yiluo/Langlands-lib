# Regularity and inversion for a graded maximal reflection

`MainDiagram.MaximalRegularityStatement` combines the analytic and
normalization arguments for AGIKMS, Theorem 6.5.1, Step 4 (pp. 115–117).
This derived statement uses the two grades of §1.7 and the decomposition
of the Weyl operator into a same-Levi operator and a left translation in
§A.6 (p. 151). It works on the induced spaces of a compact series $A$,
its translate by $w$, and the translate back by the literal inverse lift.

## Inputs

The line has continuous additive slope. At the unitary parameter the two
induced actions are admissible. `LeviTensor` gives the inducing space and
form in tensor coordinates with unitary general linear and residual factors.
The form is positive definite. `Geometry` specifies the Iwasawa, modulus,
Levi and radical measure conditions for integral adjunction.

Take the blocks $C,C'$ indexed by the two orders of the inducing parabolic
and its pullback, with inversion fields $I,I'$ evaluated at the representative
and its inverse. The blocks must be opposite for the chosen self-dual measure,
and the forward left scalar must have norm one at zero. Set
$\zeta=(C'.\mathrm{left}(I',0)C.\mathrm{left}(I,0))^{-1}$.

`OnChamber` uses the same-Levi measure obtained by transport from the Weyl
quotient. It requires closedness of the Levi, `ReflectionMeasure`, and a
point presentation in the indicated direction. For the forward series this
is the given line. For the translated series it is the line with parameter
negated. In each case the specified same-Levi entry must have its integral
formula on nonempty open sets arbitrarily far into that chamber and its
normalized left translate must have a common denominator for compact
coefficients. `ArthurRelations` requires the two product identities, the
two diagonal identities and the conjugation relations for these families
and the twice-translated family near zero off zero. The claims concern
families satisfying these inputs. There is no assertion that an arbitrary
extension of a single continued entry satisfies the Arthur relations.

## Conclusions

For some $c>0$ there are two Weyl families with integral formulas on
$\Re s>c$ and $\Re(-s)>c$ respectively, with multipliers
$C.\mathrm{multiplier}(I,s)$ and $\zeta C'.\mathrm{multiplier}(I',-s)$.
Each `RegularIntegral` gives cleared compact coefficients, meromorphic
normalization on the whole plane and holomorphy in compact charts at zero.
After the canonical identification of the twice-translated space,
`SpecializedPair` gives inverse bijections at zero, adjunction and
preservation of the compact pairing by the outgoing operator. The values
at zero are constructed as part of the conclusion.
