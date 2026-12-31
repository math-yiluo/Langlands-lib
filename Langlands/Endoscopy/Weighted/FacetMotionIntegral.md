# Integrality under a chart restriction

This comparison uses the two tests in `Chart.OriginModel.mem_integralPoints`.
The only Lie algebra condition left in `originIntegralRestriction_of_lie` is
preservation of the ambient lattice by the integral points of the subgroup,
as specified by `OriginLieRestrictionStatement`. Assume $k$ is finite,
`WaldspurgerGood N (ringChar k)` and `Module.finrank ℤ D.X ≤ N`. Use the
same local field, frame and tame grading for $C$ and $C₀$. Suppose $R ⊆ R₀$,
$C₀$ is normalized by the words $W$, and $C₀$ restricts to $C$ along $j$.
For any split chart $S$ and origin model for $C,S$, take a geometric point
$x$ over the separable closure integral in this model. The assertion is that
for each ambient Lie vector $X$, its transform by the adjoint action of
$j(x)$ satisfies `C₀.splitBound 0 0` if and only if $X$ does. There is no
normalization or rationality hypothesis on $S$.

For the character test, a regular function is bounded on the integral points
by `IntegralModel.exists_valuation_bound`. If the values of the function on
the powers of an integral point are the powers of a scalar, its absolute
value is at most one. An ambient character pulls back to a regular function
on the subgroup. In the opposite direction, a subgroup character extends
as a regular function on the ambient group because the inclusion after
base change is a closed immersion of affine schemes. The extension agrees
with the character on the powers in question. This argument needs no
extension as a character.

`MotionIntegral.map_sections` compares geometric postcomposition with the
section map for the base change. The Lie bound pulls back from the ambient
group by functoriality of the adjoint action and `Chart.Restricts.splitBound_map_iff`.
Thus `Chart.OriginModel.integral_of_image` gives the reverse implication
unconditionally, while `Chart.OriginModel.image_integral_iff` isolates the
Lie bound in the forward implication.
