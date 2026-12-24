# Continuity of absolutely convergent orbital integrals

Let $R$ be a complex linear map from a test space $X$ into functions
on a measure space $(Y,\nu)$. Assume $Rf$ is integrable for each $f$.
The real seminorm `integralSeminorm` is
$$
p(f)=\int_Y |Rf(y)|\,d\nu(y).
$$
The triangle inequality and scalar homogeneity follow under the integral.
Suppose $X$ is first countable and $f\mapsto Rf(y)$ is continuous for
each $y$. Apply Fatou’s lemma to the neighborhood filter at $f$.
Pointwise continuity identifies the pointwise lower limit, giving lower
semicontinuity first for the extended nonnegative integral and then for
$p$. On a barrelled space this seminorm is continuous. The absolute
value of the integral is bounded by $p$, so `continuous_integrateForms`
follows by continuity at zero.

For `continuous_restriction`, evaluate the weighted orbit restriction at
a representative of a left coset. This is a fixed scalar times a point
evaluation or the zero form, according to the centralizer character.
Assume a finite-dimensional model, a weakly locally compact σ-compact
group, and completeness of each fixed support stage. Each stage has
countably generated additive uniformity by first countability, hence is
a Baire space and is barrelled over the reals. `continuous_orbit` applies
the integral argument on each stage and uses the inductive limit property.

For the orbital forms of `ArchIntegrals`, `continuous_source` and
`continuous_individual` multiply by their respective fixed normalization
factors, and `continuous_stable` takes a finite sum. These conclusions
use `SourceConverges` or `StableConverges` and the corresponding stage
completeness assumption. They concern continuity in the test variable
at each fixed regular index.

This is a derived argument for the topologies in Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1, I.5.2,
pp. 120–121.
