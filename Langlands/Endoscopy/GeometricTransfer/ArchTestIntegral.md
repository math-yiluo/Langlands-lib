# Continuous integral operators on archimedean tests

The constant term in Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, I.3.1, pp. 56–57, motivates a general continuity criterion for the test spaces of `ArchTest`. It applies also to tests with compact support modulo a central subgroup when the stated hypotheses on the support stages hold.

Let $A,B$ be test spaces on Lie groups $G,M$ modelled on finite dimensional real spaces. Each group is weakly locally compact and sigma compact. Assume that all fixed support stages of both test spaces are complete for their derivative uniformities, and supply a compact exhaustion of the base bounding supports in $B$. The theorem `continuous_of_stage_values` treats a linear operator $L$ to $B$ whose scalar values $(Lf)(y)$ are continuous on each source stage. On any fixed source stage these values compare $L$ with the countable family of Fréchet stages of $B$. Point evaluations on the target stages are continuous and separate tests. Thus `FrechetStages.continuous_of_coordinates` gives continuity on the source stage. The final locally convex topology of $A$ gives continuity on the whole space.

`continuous_integral` applies this criterion to

$$ (Lf)(y) = r(y) \int_Z w(y,z) f(a(y,z))\,d\mu(z). $$

For every $y$ and every test $f$ the integrand must be integrable. On a fixed support stage of $A$ its value at each $z$ is a scalar multiple of a continuous point evaluation. The stage is complete with countably generated uniformity, hence Baire and barrelled. `ArchIntegrals.continuous_integrateForms` then gives continuity of the integral by lower semicontinuity of its absolute integral seminorm.

`integralOperator` constructs the continuous linear map directly from integrability and the hypothesis that the output function belongs to $B$ for each test. Linearity follows from `integrateForms` in each coordinate. Smoothness and support of the output must be established when applying the construction.
