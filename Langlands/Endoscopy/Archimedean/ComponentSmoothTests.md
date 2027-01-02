# Smooth tests in the two charts of a real component

`ComponentSmoothTestsStatement` compares the two descriptions of test functions needed to apply the bounds of Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, IV.3.4–5, pp. 461–464, to a real K-space. It is an internal comparison for one component in a rational chart.

Let $c$ be a `KOrbital.Component` for an automorphism of a real group scheme and let $R$ be a real reductive group structure on the same group of real points. The group topology is the rational point topology. The Lie group charts supplied by $c$ may differ from the exponential charts of $R$. Use `cartanChoice` to select the maximal compact of $R$ for the component.

The model space of the orbital chart is finite dimensional and the rational twist is topological. For any base point the `Tests.smooth` structure of the rational twist equals `component` with the indicated maximal compact. In particular the left and right compact actions use the same subgroup and translations. There is a unique complex linear equivalence of the test spaces preserving the underlying functions pointwise.

Local compactness and a chart give a compact neighborhood in the model space. Automatic smoothness for continuous homomorphisms between finite dimensional real Lie groups applies to the identity in both directions. In rational coordinates a left torsor chart acts by right multiplication by its base point. Thus the condition of being smooth and compactly supported in every torsor chart gives the same functions as the orbital chart. This comparison concerns the test submodules and their compact actions. It does not assert equality of locally convex topologies on the test spaces.
