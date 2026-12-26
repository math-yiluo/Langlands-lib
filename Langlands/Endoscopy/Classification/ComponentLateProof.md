# Proof of the late implications with the component criterion

`Langlands.Endoscopy.Classification.componentLate` proves [`ComponentLateStatement`](ComponentLate.md).

`CharacterQuotient.unitary` sends $v$ to the function $g\mapsto f(\rho(g)v)$. The transformation law puts this function in the coinduction of the character and right translation intertwines the action. If the function vanishes, irreducibility and $f\ne0$ imply $v=0$. Twist the ordinary positive form on $\mathbb C$ by the character of modulus one, sum over the finite coset space and pull the coinduced form back along this injection.

`LocalSystem.of_temperedTests` applies the result to each irreducible model in the abelian index-two case. There the component criterion is precisely unitarizability. In the complementary case it uses the coefficient bound and [tempered unitarizability](TemperedFormsProof.md).

`LocalSystem.componentLateSteps_of_sources` first applies `lateInput_of_earlier` with the all-parameter relations. For the second implication it uses the tempered test when available by temperedness of the parameter. In the remaining cases the standard degree is positive. For distinct good blocks without a paired remainder the late fibre gives the result by `Fibre.unitary_members`.

Otherwise extract the smaller packet relations from `Below`. Together with the current all-parameter relations and the residual input these give an assigned normalized presentation by `normalizedInductionOfSmaller`. The general linear identifications give positivity by [LateSpeh](LateSpehProof.md). In `component_unitary_of_induction` the residual models already have invariant positive forms by `Below`. Normalized induction preserves the forms. For each target occurrence choose a preimage in the assigned decomposition. Its inclusion is injective by the retraction, so restriction gives the desired form, including when a label repeats.

For the simultaneous application specialize the degree to that of each index. Apply both implications successively at `oddSO 2` and evaluate at `mixedPlane`, using its two previously established exclusions.
