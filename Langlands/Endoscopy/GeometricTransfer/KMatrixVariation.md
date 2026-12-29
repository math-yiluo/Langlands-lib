# Changing a normalizing section in a real matrix datum

This construction concerns the conjugation condition in Mœglin–Waldspurger I.1.5, expressed by `Data.EndoscopicDatum.conj`, and the dual torus calculations of I.2.2–3. Fix a real matrix datum $E$ with twisted element $s$ and central cocycle $a_E$. `NormalizingSection` supplies a homomorphism $u$ from a dual torus into the ambient dual group and a continuous homomorphic section $w\mapsto(c(w),w)$ of the subgroup of $E$. Conjugation by $c(w)$ and $s$ on the image of $u$ must induce the stated Weil action and the given twist respectively. The continuity hypothesis on $u$ concerns maps from the real Weil group continuous in every integral coordinate. Injectivity of $u$ is unnecessary for these identities.

For the angular cocycle $k$ of `KAngularCocycle` and a sign $b=t(-1)$, the new section and element are

$$ c'(w)=u(k(w))c(w),\qquad s'=u(b)s. $$

`modify` uses the cocycle law and the normalizing relation to prove multiplicativity. `continuous_modify` and `modify_mem` give continuity and membership in the ambient L-group. `element_mem` places the new element in the twisted dual space. Commutativity in the torus leaves both actions on its image unchanged.

`compatible` multiplies out $s'c'(w)$ using the original conjugation equation. The relation $b\widehat\theta(k(w))=k(w)w(b)$ and centrality of $a_E(w)$ give $s'c'(w)=a_E(w)c'(w)s'$. `variation_conj` supplies that relation from `Difference.intertwines` for the exponent lifting the norm through $1-\theta$. This calculation assumes the given normalizing section and concerns the changed section and element. It does not assert existence of a normalizing section for an arbitrary datum or identify the new connected centralizer.
