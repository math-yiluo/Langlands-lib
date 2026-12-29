# The norm on the splitting module with lattice coefficients

Let $G$ be a finite group acting on an abelian group $A$, written
multiplicatively. Let $c$ be a normalized two-cocycle, $S$ its
[splitting module](CocycleSplittingExtension.md), $I$ the augmentation
ideal and $D$ any integral representation of $G$ that is free as a module
over the lifted integers. All tensor products have the diagonal action.
Suppose the class of $c$ satisfies `Tate.IsTateClass`. This means that on each
subgroup $H$ the first cohomology of $A$ vanishes and the restriction of
the class generates the second cohomology with order $|H|$.

`splitting_tensor_tate_isZero` gives vanishing of all Tate cohomology of
$S\otimes D$. In degrees $-1$ and $0$ this gives
`splitting_tensor_norm_bijective`, the isomorphism
$$
 N:(S\otimes D)_G\longrightarrow(S\otimes D)^G,
 \qquad [v]\longmapsto\sum_{g\in G}g v.
$$

## Proof

The proof derives this from `Tate.freeTensorCup` and
[`scalarDoubleBoundaryClass_eq`](CocycleSplittingClass.md). The latter
identifies the class of $c$ with the double connecting image of $1$ for
$$
 0\to I\to\mathbb Z[G]\to\mathbb Z\to0,
 \qquad 0\to A\to S\to I\to0.
$$
These sequences split as modules after forgetting the action, so they
remain exact after tensoring on the right with $D$. The lemma
`tensorCup_delta_bijective_iff` applies the first-variable boundary law for
the tensor cup. When cup with a quotient class is bijective, cup with its
boundary is bijective precisely when the connecting map for the tensored
sequence is invertible in the corresponding degree.

Cup with the class of $1$ is bijective by the left unit isomorphism.
The regular representation tensored with $D$ is Tate acyclic by the
coinduction calculation, so the first connecting map is invertible. Thus
cup with the first boundary is bijective. Cup with the second boundary is
bijective by the Tate class hypothesis and `freeTensorCup`. The lemma
now gives invertibility of the second connecting map in every degree.
Exactness on both sides of the middle term gives the asserted vanishing.
