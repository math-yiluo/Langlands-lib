# Maximal split tori of rational Levi factors in chart tori

`MaxApartmentLeviStatement` concerns two charts for the same tame grading over a local field $F$: $C$ with root index set $R$, and $M$ with root index set $S \subseteq R$. The charts restrict along a rational homomorphism $j : M.G \to C.G$ (`Chart.Restricts`). Assume that $j$ factors as $l$ followed by $p$, where $p : Q \to C.G$ is a parabolic subgroup (`IsParabolicSubgroup`) and $l : M.G \to Q$ is a rational Levi subgroup of it (`IsRationalLeviSubgroup`). The statement asserts: if the chart torus of $M$ contains a maximal split torus of $M.G$ (`Chart.MaxApartment`), then the chart torus of $C$ contains a maximal split torus of $C.G$.

No prime or rank bound is assumed.

## Mathematical content

Let $T$ be a maximal split torus of $M.G$ whose geometric points lie in the chart torus of $M$. Its image in $C.G$ is the required torus.

- `leviCentralizerCharacterization` identifies the Levi with the centralizer of its split component $A$. By `IsSplitComponent.exists_commFactor_of_isMaximalSplitTorus`, $T$ contains $A$. A split torus of $C.G$ containing $j(T)$ is commutative and contains $j(A)$, so it lies in the centralizer of $j(A)$, which is $j(M.G)$. Maximality of $T$ in $M.G$ then shows that the larger torus equals $j(T)$. This gives `IsMaximalSplitTorus` for the composite.
- `Chart.Restricts.torus_reverse` expresses the image under $j$ of each geometric point of the chart torus of $M$ as a point of the chart torus of $C$. This applies in particular to the points of $T$.

This file states the assertion and does not prove it.
