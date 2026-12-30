# A criterion on the imaginary parameters

In Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, IV.1.4, p. 433, the input to the trace transform is a smooth compactly supported function in Haar coordinates. Its induced characters are evaluated at unitary twists. The target consists of Weyl invariant families of entire functions of the prescribed growth. `PW.Levi.QuotientCriterionStatement` separates the algebraic content of that assertion from the passage to the two topologies.

Take a finite set of Levi indices and a finite group acting by continuous complex linear automorphisms of the product of the corresponding Paley–Wiener spaces. `Langlands.Stabilization.Local.WeightedReal.AxisPoint` indexes triples of a Levi, an elliptic index and an imaginary parameter. `axisValues` restricts an invariant family to these points. The fixed space has the subspace topology from the product of the inductive limits.

Let $A$ be orbital data with a real locally convex test space compatible with its complex structure. Use a countable cover by Fréchet stages as in `ArchOrbital.TestStages`, with continuous complex scalar multiplication on each stage. Assume that continuity of linear maps from tests to each Levi space can be checked on these stages. Let $D$ be a linear family of scalar functionals indexed by `AxisPoint`, each continuous on every stage.

Then there is a unique complex linear homeomorphism from the orbital quotient to the fixed space giving $D$ on tests after restriction if and only if the following two equalities hold.

* The kernel of $D$ is the joint kernel of the specified orbital integrals.
* The range of $D$ is the range of `axisValues` on the fixed space.

This derived criterion applies to abstract orbital data and a specified action. It leaves the identification of the trace functionals, the Weyl action and the two algebraic equalities to the particular group. Holomorphic uniqueness, automatic continuity on the covering stages and inverse continuity for finite group invariants account for the topological conclusion.
