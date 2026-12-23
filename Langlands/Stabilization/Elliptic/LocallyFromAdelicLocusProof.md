# A conjugator over the geometric adeles

`locallyFromAdelicLocus` proves [the local-to-adelic implication](LocallyFromAdelicLocus.md).
Write $K=\bar F$, $R=\mathbb A_F\otimes_F K$, and $H=J_K$. The argument below is a derivation from the Library's adelic tensor comparison, idempotent patching, orbit and descent results. Its key distinction is between showing that a point satisfies the equations of a closed orbit and lifting that point to an actual conjugator. The local hypotheses give the first step. Triviality of $\operatorname{Pic}(R)$ gives the second.

## Two properties of the geometric adeles

Every finite family in $R$ lies in a single $\mathbb A_F\otimes_F E$ for a finite subextension $E/F$ of $K/F$. Indeed, take all the right factors in finite tensor expressions for the family and adjoin them to $F$ (`GeometricAdeles.exists_stage`). The map `stage` into $R$ is injective by flatness over $F$. Swapping the tensor factors and applying `numberFieldAdeleTensorEquiv` gives the ring isomorphism `stageEquiv` with $\mathbb A_E$.

* **Field tests detect zero.** Suppose an element of $R$ maps to zero under every $F$-algebra map into an algebraically closed field whose restriction to $\mathbb A_F$ factors through a place projection. Represent the element at a finite stage. For each place $u$ of $E$ above $v$, take an algebraic closure of $E_u$. Embed $K$ in it over $E$, and use the completion map from $F_v$ to $E_u$ on the adelic side. The resulting tensor map on the finite stage agrees with projection at $u$ followed by the field inclusion, as is checked on pure tensors. Thus all infinite and finite components of the corresponding adele vanish (`GeometricAdeles.eq_zero`).
* **Invertible modules are free.** For an invertible $R$-module $M$, write $1=\sum_i f_i(m_i)$ using the evaluation isomorphism $M^\vee\otimes_R M\simeq R$. Take the scalars $f_i(m_i)$ to one finite stage, where they still sum to one. By `exists_adele_idempotent_patch` over $\mathbb A_E$, we obtain pairwise orthogonal idempotents $e_i$ in $R$ such that $\sum_i e_i f_i(m_i)$ is a unit (`GeometricAdeles.patch`). This unit is the value of $\sum_i e_i f_i$ on $\sum_i e_i m_i$. The resulting surjection $M\to R$ is bijective by invertibility. This proves `GeometricAdeles.pic`.

## The orbit equations

Let $w$ be the chosen representative of `z` extended to $H(K)$. Base change preserves both maximality of its torus and the description of that torus as its point centralizer. The torus splits over $K$.

For each $K$-algebra $A$ with compatible $F$-structure, `InnerIdentification.transfer` combines `Lie.affineBaseChangeEquiv` with the given natural group isomorphism to identify $H(A)$ with $G(A)$. It commutes with scalar extension and takes $w_A$ to the extension of `e.point z`. Let $y\in H(R)$ correspond to the extension of $x$ along the left tensor inclusion.

Under each field test above, give the target field its $K$-structure by restricting the test to the right tensor factor. Now `e.LocallyFrom z x` and naturality give conjugacy of the images of $w$ and $y$. Thus every function in the defining ideal of the schematic orbit image evaluates at $y$ to an element of $R$ killed by all these tests. It vanishes by `GeometricAdeles.eq_zero`. Affineness then gives the factorization of $y$ through the orbit image (`ToralDescent.factor`).

## Lifting through the orbit map

`ToralDescent.closed` uses `TorusFixedOrbit.exists_isClosed_orbit_of_torus` to obtain a closed set whose rational points are precisely the conjugates of $w$. The entire orbit map lands there, since a nonempty open preimage of its complement would contain a closed point, rational over $K$. Every rational point in the closure of the image therefore lifts. The rational closure criterion `CentralizerProduct.isClosed_range_of_rational_closure_points` gives closedness of the range.

Consequently the projection to the schematic orbit image is faithfully flat. Pulling it back along the factorization of $y$ gives a faithfully flat affine cover of $\operatorname{Spec}R$ with a conjugator $g$ satisfying $gwg^{-1}=y$ (`ToralDescent.lift`). On overlaps the differences $g_1^{-1}g_2$ form a cocycle in the centralizer. Since it is a split torus and the base has trivial Picard group, `SplitSolvablePicard.picCocyclesVanish_of_isSplitTorus` writes these differences as $d_1d_2^{-1}$. Hence $gd$ agrees on overlaps and still conjugates $w$ to $y$. Effective epimorphism descent produces the required conjugator over $R$ (`ToralDescent.descend`).

Finally `InnerIdentification.conj_geometric` transports this conjugacy back to $G(R)$ and reverses its direction. Equality of conjugacy classes is exactly membership in `adelicLocus F G (e.image z)`.
