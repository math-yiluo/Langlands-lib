# Orbital quotients on a disjoint union

In the setting of Mœglin–Waldspurger, vol. 1, I.1.11, I.2.3–4 and I.4.11, the source has finitely many components. Fix coordinates for their Haar lines and a common frame `m` for the family. `ArchOrbital.familyTests` forms the product of their test spaces and indexes orbital evaluations by the disjoint union of the regular index sets. `ArchOrbital.family` uses the product topology on the tests and the sum topology on the points. For infinitely many components this definition still uses the product, without any assertion about compact support on the union.

`Family.kernel` identifies the joint kernel component by component. `Family.equiv` is a continuous linear equivalence from the quotient to the product of the component quotients. The induced map is injective by orbital separation. Lifting one representative in each component gives surjectivity. For continuity in both directions use the quotient property of the family projection and of the product of the open surjective projections. `equiv_proj` and `eval` identify the projection and every orbital value in these coordinates.

`Family.away` tests disjointness of topological support from any given subset on each component. The proof pulls back closure through the open continuous inclusion of each summand. No closedness of the prescribed subset is required.
