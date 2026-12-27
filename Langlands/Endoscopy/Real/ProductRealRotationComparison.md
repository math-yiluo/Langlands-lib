# Recovering occurrence coefficients from two-block character sums

Fix a discrete orthogonal real parameter with a marked oriented spectrum, a compact Cartan frame and a rotation model. Use the chamber order for the exponents, retaining the signs of the oriented placement. `Frame.comparison_data` obtains both a `SignBlock.Presentation` in this order and orthogonal blocks admitting a `RealPacketProjection`. It uses the elliptic lift in the orientation hypothesis and `exists_presentation` after removing the permutation.

For a centralizer element $y$, put $u=S.E^{-1}(y)$, the signs on the ordered planes. `IsRotationInvariant.assignmentSum` is the finite sum

$$
  \sum_{v\in\mathrm{RotationSigns}(u)}
      \mathrm{assignmentFactor}(u,v)\,\mathrm{assignedTrace}(a,u,L,J,l,v).
$$

Here $v$ assigns the two blocks of $u$ to the rotation coordinates with the prescribed sizes. The first factor includes the ordinary cohomological pairing for the given invariant, the relative sign, shuffle and mixed discriminant factor. The second uses the paired traces on the matched coordinates with the flips of $a$. This packages the sum from `ProductRealRotationTransfer`. The definition allows arbitrary trace functions. The comparison requires `IsClassTrace` on both restrictions of the chamber weights, including the empty-block convention $(1+d)/2$.

In `Frame.rotationPacket_trivial_iff`, the reference signature under `spectralSigns` corresponds exactly to the unpermuted placement class. In `rotationPacket_geometric`, a marking with the signature of a given class identifies its row at the projection of $y$ with the ordinary pairing against $u$. Both computations use the evaluation of the packet pairing, with the latter also using uniqueness of the projection and the invariant formula for strong rotations.

`componentCharacter_transfer` evaluates the weighted character there on every indicated Cartan lift of a strong rotation. It is the assignment sum multiplied by `identityComponentCartanNumeratorSign P P hc`. The proof rewrites the projection in plane coordinates and applies `weightedCharacter_transfer`. Conversely `comparison_iff` shows that this formula on all such lifts determines the coefficient of every oriented class at the given $y$. Indeed, every strong Cartan element supplies its own rotation with the original marking and trivial invariant. Taking that element as lift gives equality of weighted characters on the strong set, where `weightedCharacter_strong_iff` separates the coefficients.

`componentComparison` combines the character formula with `Presentation.factorization` for the same $y$. Conjugation by the presenting element factors the section through the two blocks over the common Weil group, and the conjugate of $y$ centralizes the image of that embedding. These are derived computations for the given traces and models. They do not identify the smaller traces with normalized packets of the factored sections, establish Whittaker genericity, or identify the assignment factors with normalized transfer factors.
