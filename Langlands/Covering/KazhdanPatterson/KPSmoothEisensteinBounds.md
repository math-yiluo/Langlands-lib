# Compact bounds for the given smooth Eisenstein family

`kpSmoothEisensteinBounds` works in positive rank with finite covering group. The input is a family `Eis` agreeing with the flat Eisenstein series on its convergence chamber, scalar meromorphic on a common domain `U` for every smooth section and group element. For a subset `V ⊆ U` and scalar normalizer `N`, assume the pointwise limits of `N z * Eis z a g` at zero along `V` exist for all sections `a` and all `g`.

For each section `f`, the theorem gives continuity in the group variable for `z ∈ U`. On each compact set of group elements it gives local uniform bounds for `Eis z f` along `U` at every point of `U` and locally off divisors in the ambient parameter space. It also gives a uniform bound for `N z * Eis z f` near zero along `V`.

## Proof

The construction of a fixed level and the translation argument follow `KPThetaResidueContinuity`. Take a lift of an archimedean coordinate neighbourhood of the identity. The flat right translates of `f` as the parameter and lift vary have a common finite level. Use their joint continuity in the fixed-level section space, a closed subspace of a uniform growth Fréchet space. At each group element `g`, `kpContinuedEisensteinEvaluation` gives a family of continuous linear forms on this space. Denote the forms by `T g z`, extending by zero outside `U` for convenience.

For a fixed lifted archimedean translation, evaluation of the translated section by `T g z` equals evaluation of the original family at the translated group element. On the convergence chamber this follows from the flat translation identity. `eqOn_of_meromorphic_forms` extends the equality to `U` using point evaluations of sections as separating forms. Finite-level invariance and local decomposition then give a neighbourhood of `g` on which

\[
  \mathrm{Eis}(z,f,b)=T(g,z)\bigl(w(z,b)\bigr),\qquad z\in U,
\]

with `w` continuous at every parameter and every `b` in the neighbourhood. In particular this proves the claimed continuity in `b`.

Use `exists_joint_bound_test` from `KPCompactScalarBounds` once at the centre `g`. Scalar meromorphy on the test vector gives local boundedness off a divisor common to the entire neighbourhood, and continuity gives boundedness near each point of `U`. Compose the joint bounds with `w`. Apply the test separately to the forms `N z • T g z` on `V`, using the assumed limit for the resulting test vector at `g`. Compact induction yields the three bounds.
