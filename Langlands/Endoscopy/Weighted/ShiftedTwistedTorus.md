# The twisted differential and the geometric orbit embedding

Let $S$ be the lower Lie centralizer and let $T$ denote the ambient torus of a `TorusPlacement`. A `Twist` consists of an automorphism $\theta$ of $T$ fixing the morphism $S\to T$ and a morphism $a:T\to V$ to a torus for adjoint coordinates. `twisted` is the differential
$$
 T_{\mathrm{sc}} \longrightarrow T \xrightarrow{1-\theta} T \xrightarrow{a} V.
$$
The upper Lie torus maps into its kernel by `killed`. Indeed, the square of tori identifies the composite into $T$ with one through $S$, and $1-\theta$ vanishes there.

Given a pinned torus for this complex whose simply connected inclusion is the ambient one, `embedding` constructs the `OrbitEmbedding` of the Lie factor. It uses the group homomorphism in the covering square and the map of geometric points induced by the lift into $T_{\mathrm{sc}}$. The identity `inclusion_preimage` allows the stabilizer condition to be read from the same abelianization inclusion.

`continuousDual` tests regularity by continuity after evaluation on each cocharacter. Such cochains include the constant identity and are preserved by pullback, giving the map `restriction` via the dual square of cocharacters. `identityMap` permits identity coordinates on a complex. On the ambient dual torus `dualTwist` is pullback by the inverse automorphism. `invariant` proves that applying it before restriction to $S$ does not change the restricted dual point, by composing cocharacters with the equality expressing that $\theta^{-1}$ fixes the inclusion of $S$.
