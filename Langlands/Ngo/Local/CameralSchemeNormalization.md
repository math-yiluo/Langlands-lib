# The normalized cameral algebra as a scheme over the disc

`Langlands.Ngo.Local.cameralSchemeNormalization` relates the local cameral
algebra of Ngô, *Le lemme fondamental pour les algèbres de Lie*, §3.8,
p. 49, to the normalization of a cameral curve used in §4.9, p. 70.
Over an algebraically closed field of good characteristic, take a toral arc
with nonzero root discriminant and the finite module structure on its cameral
algebra over the power series ring. The algebra is reduced and the spectrum
of `normalizationMap` satisfies `IsCurveNormalization`. In particular the
statement allows several irreducible components.

The proof first treats a reduced Noetherian ring $A$ and a finite
$A$-algebra isomorphic over $A$ to the integral closure in the total ring of
fractions. On the whole affine open of $\operatorname{Spec} A$,
`preimageNormalizationIsoSpecIntegralClosure` identifies this spectrum with
the normalization scheme. Its compatibility with the structure maps
transports normality and birationality. The criterion
`isCurveNormalization_iff` then gives the required isomorphism over an open
dense on both sides.

Now let $C$ be finite free over a discrete valuation ring $R$ with fraction
field $F$, and suppose that $Q=F\otimes_R C$ is étale over $F$. By
`NormalizedCover.normalization`, $Q$ is the total ring of fractions of $C$
and the integral closure of $R$ in $Q$ is finite over $R$ and is also the
integral closure of $C$ in $Q$. The product decomposition of an étale
algebra over a field gives reducedness of $Q$, hence of $C$. Equip the
integral closure with the $C$-algebra structure from `NormalizedCover.pullback`.
Its finiteness over $R$ implies finiteness over $C$. Uniqueness of integral
closure and the localization equivalence between $Q$ and `FractionRing C`
provide the algebra isomorphism of the first step.

Finally `CameralNormalization.cameralNormalization` supplies freeness and
generic étaleness for the arc. Applying the preceding result with $R=K[[t]]$
and $F=K((t))$ proves the assertion.

`cameralSchemeNormalization_iso` compares any other normalization $\xi$
with this one by the unique isomorphism over the cameral cover. The
isomorphism intertwines any lift of a Weyl translation along $\xi$ with
the action on the normalized algebra, using the inverse Weyl element on
functions. Indeed, the translation is an isomorphism by the group law,
so its composite with $\xi$ is birational and sends component generic
points to component generic points. Both sides of the equivariance equation
lift this composite, one by hypothesis and the other by `normalizedAction_map`.
Uniqueness of the lift from the normal source gives the equation.
