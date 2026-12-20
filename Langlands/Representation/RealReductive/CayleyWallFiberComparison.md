# From a connected comparison to the full wall coefficient

`isWallCoefficientTranslation_of_connected` compares two discrete wall series
with parameters $\lambda+\xi$ and $\lambda$ for the same wall data. It takes
two hypotheses about translation.

* For any connected discrete series of the specified parameters on the zero
  Levi, the translation of the upper module by the restriction of the zero
  split weight factor is equivalent to the lower module.
* On the full translated block the compact coroot half-period acts by
  `wallResidualSign` at $\lambda$.

The conclusion `IsWallCoefficientTranslation` includes the full module
comparison and both infinitesimal characters. The construction
`exists_translatedWallFiber` only needs the upper wall series and its
admissibility. It permits singular lower parameters.

The proof uses the definition `IsWallLeviSeries` by induction from the
identity component enlarged by the coroot half-period. The connected series
is admissible by unitarity and irreducibility. The finite-index model gives
the coset fiber by `exists_cosetFiber_finiteIndex`, and the central action on
the full series follows from `wallLeviSign_action_of_induced`. The parameter
character on the zero Levi is the pullback of `connectedWallLeviCharacter`
by `cartanSliceParameterCharacter_comp_lieEquiv`. Thus `CosetFiber.translation`
identifies the upper translated fiber with `connectedWallCoefficientBlock`.

For `CosetFiber.isEquivalent_of_involution`, compose projection, the connected
equivalence and inclusion. The reverse composite uses the inverse equivalence.
Their products give the two projections. Compact elements in the inducing
subgroup are compact elements of the identity component times either the
identity or the involution, by parity of the exponent. The specified scalars
therefore give equivariance on this subgroup. Summing conjugates via
`IsCosetProjection.isEquivalent` gives the full equivalence, and
`isWallCoefficientTranslation_iff` supplies the infinitesimal characters.
