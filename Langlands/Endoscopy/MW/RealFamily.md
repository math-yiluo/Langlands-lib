# Ordinary real families and the finite cohomological image

The choice of representatives on p. 17 of C. Mœglin and J.-L. Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1 (2016), I.1.11 (`moeglin-waldspurger-2016-twisted-stabilization-1`, PDF SHA-256 `2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`), specializes to the entire projected image for the trivial twisting action. This gives a criterion for the existence of an ordinary family containing a prescribed component. It also separates the finiteness question from the construction of individual real forms.

For a real [component](../../Stabilization/Geometric/Frame.md) $A$ with group $G$ and simply connected derived cover $S$, the set `FixedClasses A (Iso.refl _)` in [KSpace](KSpace.md) is the image of $H^1(\mathbb R,S)$ in $H^1(\mathbb R,G)$. `RealImageFiniteStatement` asks that this set be finite for every $A$. `RealComponentExistenceStatement` asks for an ordinary local K-group containing $A$ with its given derived subgroup and cover.

`RealFamilyStatement` has two parts.

* Assuming [realization of individual pure charts](PureFrame.md), component existence is equivalent to finiteness of the projected image.
* Component existence implies both ordinary family existence for each connected reductive real group and [twisted K-space existence](KSpaceRestriction.md) for every real twisting automorphism of such a group.

Neither the individual realization nor the finiteness assertion follows from this criterion alone.
