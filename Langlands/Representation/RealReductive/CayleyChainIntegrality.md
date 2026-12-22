# Integrality at a successive Cayley step

`IsDominantWallPair S β lam` records the two positive systems obtained by adjoining
$\beta$ or $-\beta$ to a finite set $S$ omitting both roots. The parameter must
be dominant on the positive side. This is a chamber condition derived from the
construction of `IsCompactRegularWall` and the parity computation on adjacent
chambers. It is useful before analytic integrality is known.

## Choosing the chambers

`exists_isDominantWallPair` assumes that the Cartan is compact, that $\beta$
is a root and that its pairing with $\lambda$ is zero. The vector dual to
$\operatorname{Im}\lambda$ belongs to the kernel of $\beta$. Move it by a small
positive multiple of a generic vector on that wall, obtained from
`exists_isGenericCompactRootWall`. Finiteness preserves all strict signs. Every
other root that vanished at the original vector now has nonzero value, except
for the pair $\pm\beta$. The positive roots at the perturbed vector form $S$.
The two insertions give positive systems by
`IsGenericCompactRootWall.isPositiveSystem_insert`. The sign preservation gives
dominance. At a Cayley wall, vanishing on the normal gives the required zero
pairing by the coroot evaluation formula. The count of negative coroot roots
then identifies the residual sign with the coroot parity sign.

## Testing the periods

`integral_of_parity_and_centralAction` uses `isAnalyticallyIntegral_of_wallLeviAction`
to test the residual weight. The full zero Levi must act by the parity sign on
the coroot element. For a central tangent exponential one nonzero vector
suffices. Take it in the image of a connected representation with
`HasCartanCentralAction` at the restricted parameter. Evaluate this action in
the chamber obtained from the wall Levi roots. Transporting the half sum to the
identity component and using `wallLeviForm_residualWeight` gives exactly the
exponential of the residual weight. Finally subtract the sum of the paired
roots, which are individually integral, to get integrality of $\lambda-\rho$.

## Extending an inner chain

`exists_compactRegularWall_of_innerChain` applies the test to the inner
normalized induction. A parity eigenvector on the discrete series forces
scalar action by irreducibility and centrality. The compact model carries this
scalar to the full inner induction. An embedded component constituent induces
an isometric embedding by `IsComponentConstituent.exists_induction_embedding`,
which composes the induced coefficient map with the inverse component
induction equivalence. The inner signed chain supplies a common-parameter sum
of limits and hence its central action by `HasLimitSumAt.hasCartanCentralAction`.
Regularity on compact roots gives simplicity of the distinguished singular
positive root.

`hasSignedCayleyChain_of_normal_zero` uses this wall in
`hasSignedCayleyChain_of_innerChain`. The hypotheses include connected full
real points, a compatible nested parabolic pair, discrete series with imaginary
parameter vanishing on the outer split space, the sign eigenvector and the
specified inner chain. `hasSignedCayleyChain_wallParameterLift` takes the inner
parameter on the zero Levi Cartan and uses its lift by zero on the normal. It
still requires the lift to be regular on compact roots. The chain length
increases by one.
