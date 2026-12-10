# Pasting pullback comparisons and passing to limits

`CategoryTheory.PullbackFamily.Data` assigns a category \(A_X\) to each base object \(X\) and a functor \(f^*\colon A_Y\to A_X\) to each \(f\colon X\to Y\). It specifies isomorphisms \((1_X)^*\cong\mathrm{id}\) and \((f\mathbin{\gg}g)^*\cong f^*g^*\). These isomorphisms enter the two compatibility equations for `PullbackFamily.Comparison`.

A family \(F_X\colon A_X\to B_X\) has comparison maps \(f_B^* F_Y\to F_Xf_A^*\). Given a second family \(G_X\colon B_X\to D_X\) with comparisons in the same direction, `Comparison.comp` applies the comparison for \(G\) and then the image under \(G_X\) of the comparison for \(F\). The identity equation follows by functoriality and the two input identity equations. For composition, the proof uses naturality of the outer comparison to move it past the inner comparison for \(g\), then applies the input composition equations.

`Comparison.respectsIdentity_of_respectsComposition` applies the composition equation to two identities. After using the left unit equations for \(A\) and \(B\), the proof cancels the comparison at the identity using its monicity. Naturality of the pullback identity isomorphism then gives the identity equation.

`Data.diagram` and `Comparison.diagram` apply the functors, isomorphisms and maps objectwise on a fixed diagram category. `Comparison.limitPost` uses `limit.post` to send \(f^*\lim K\) to \(\lim(f^* K)\). The identity and composition proofs compose with each limit projection, use `limMap_π` and `limit.post_π`, and apply naturality of the identity or composition isomorphism to that projection. The hypotheses require limits of the chosen shape in each category.
