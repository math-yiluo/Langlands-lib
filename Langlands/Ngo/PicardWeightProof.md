# Proof of the Picard weight comparison

`Langlands.Ngo.picardWeight` proves `PicardWeightStatement`. It is the pointwise comparison of characters in Ngô, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math. IHÉS **111** (2010), Lemma 8.2.4 and Proposition 8.2.5, pp. 143–146. There a character of $H^1(F_v,J_a)$ is transported to $H^1(k,P_v(J'_a))$ by the canonical isomorphism of Lemma 8.2.4, and the class $\mathrm{cl}(x)$ of an object of the quotient groupoid is the $\sigma$-conjugacy class of its Picard coordinate. The Lean proof uses only the hypotheses collected in `HasWeightCoordinates`.

## Transporter classes

Write $E$ for `coefficientStabilizerEquiv`, the isomorphism from the centralizer points over the separable closure to the isotropy of the base point. Its inverse commutes with the Galois action: apply $E$ to both sides and use `coefficientStabilizerEquiv_conjugate`.

Apply `Counting.transporterClass` to the inertia subgroup $I$, the element $\mathrm{Fr}$, the map $i$ from the $I$-fixed group into the extended group, the Frobenius $\sigma$ of the extended group, the point map of the presentation, the map $j$ from the $I$-fixed centralizer points, the automorphism $s$ of the Picard points, the class map `picardClass` and the projection `picardProjection`. The equivariance of the projection is `picardProjection_aut`. The identity between the two coordinates of an $I$-fixed centralizer element follows from the coordinate clause of `HasWeightCoordinates` and `picardProjection_apply`. The remaining inputs are the Frobenius comparison $e$ and its property `IsFrobeniusComparison`.

The result is the following identity. Let $b$ be a transporter of the base point, $g$ an element of the extended group with $g\cdot f(x)=f(b\cdot x)$, and $a$ a stabilizer element with $g^{-1}\sigma(g)=a$. Let $z$ be the image of the invariant of $b$ in torus cohomology under $E^{-1}$. Then $e(z)$ is the class of $\operatorname{pr}(a)$ in the twist coinvariants.

## Matching a character

Let $w(\xi)$ be the evaluation of $\xi$ through $c$ on the torsion of the twist coinvariants. Suppose $w(\xi^{-1})=\chi\circ e^{-1}$. By definition `lieOrbitWeight` evaluates $\chi$ on $z$, and `picardWeight` evaluates $\xi^{-1}$ on $c$ of the class of $\operatorname{pr}(a)$. Evaluate the assumed equality at $e(z)$, substitute the identity above and cancel $e^{-1}e$. This gives `MatchesWeight` for $\chi$ and `picardWeight c ξ`.

## The three clauses

The class of a Picard point is unchanged by $s$ (`Counting.twistClass_apply`), so the pullback is invariant.

In the cup case, the first clause of `IsTwistCharacterComparison`, a unique existence, supplies a class map $d$ satisfying `IsTorusClassMap`. The cup hypothesis on $\chi$ and `IsTorusClassMap` identify $\chi$ with the restriction of $\xi$ composed with $d$. The comparison clause then gives $w(\xi^{-1})=\chi\circ e^{-1}$, and the previous step applies.

For an arbitrary local character $\chi$, the extension clause of `IsTwistCharacterComparison` gives some $\xi$ with $w(\xi^{-1})=\chi\circ e^{-1}$, and the previous step applies again.
