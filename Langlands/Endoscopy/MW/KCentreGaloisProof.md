# Descent of the comparison of twisted centres

`kCentreGalois` uses `centreGalois` for the existence and uniqueness of each component action. To prove equivariance let $E$ be the comparison from $j$ to $i$, let $s$ be its shift of origin, and write $f,h$ for coefficient conjugation by the same $\sigma$ on $j,i$. Write $\alpha,\beta$ for the two twists. The frame gives the projected cocycle value $u$ in component $i$ and the identities
$$
E(f(x))=u h(E(x))u^{-1},\qquad s\beta(u)=u h(s).
$$
`comparison_point_galois` and `shift_galois` establish these identities by applying the base-change comparison to the frame innerness law and the descent law of the shift. Naturality of the local isomorphism converts the change of test arrow to precomposition by the Galois arrow.

`Carries.equivariant` compares the two composites. Choose $g$ aligning $E$ with the two pinnings and let $v,w$ correct $f,h$ respectively. Correcting $f$ and then applying the aligned comparison yields a group map obtained from $h\circ E$ by conjugation by $g E(v)u$. In the opposite order the conjugating element is $w h(g)$. The corresponding space maps differ by twisted conjugation by
$$
z=g E(v)u\,(w h(g))^{-1}.
$$
For this computation the proof uses the two descent identities above, the relation $E(\alpha(v))=s\beta(E(v))s^{-1}$, and the commutation of $h$ with $\beta$. Both group maps transport the pinnings semilinearly, so `Represents.adjust` removes the difference on central classes. Equivariance follows by uniqueness of the map on classes. Finally, equivariance preserves fixed points, and injectivity reflects fixed points. Restricting the given equivalence to the two subtypes gives the stated equivalence.
