# A discriminant bound for the full character pairing

`HasKPCharacterBoundOn` requires a single nonnegative upper bound for
$|D(p(x))|^{1/2}|\Theta(x)|$ on the regular semisimple part of a set,
where $p$ denotes the covering projection. The local bounds in
`KPCharacterLocalIntegrabilityStatement` imply this condition on each compact
set by taking a finite subcover, as in the elliptic case of
`LocallyBoundedEllipticCharacter.exists_bound_on_compact`.

`integrable_windowCharacterPairing` assumes the bound on the determinant
window and local integrability of $\Theta$. For a genuine square-integrable
representation, the full pairing of $\Theta$ with a normalized conjugate
coefficient on the window is then absolutely integrable. Indeed, projection
to the regular semisimple locus holds almost everywhere by
`ae_regularSemisimple_projection`. Divide the bound by the positive Weyl
factor there. The result gives a multiple of the majorant from
`integrableOn_kpWeightedCoefficient`, with the additional constant given by
the absolute value of the coefficient normalization.
