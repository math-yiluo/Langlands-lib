# Twisted trace distributions for induced elliptic sections

This is a step toward the forward compact type bound of Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, IV.3.4 (1), p. 461. It constructs individual distributions of the kind used in `LeviTraceSupportStatement` and controls their support in the elliptic section.

Let $G$ be a linear real reductive group of inner type, $K$ its maximal compact, $B$ a topological twisted space with point $\delta$, and $\omega$ unitary. Fix a `LeviSection` with index set $J$ and outer parabolic $P$. In particular the chosen point in the twisted space of the full Levi acts compatibly with exponentiation, preserves the split centre at Lie algebra level and acts periodically on the group centre. For $j\in J$ choose a parabolic $Q$ in the full Levi of $P$ having the prescribed Levi subgroup of the elliptic lift at $j$. `LeviSection.induced` uses normalized induction of the lift inside that full Levi at exponent $\nu$, restriction to the zero Levi of $P$, and normalized induction to $G$ at exponent $\eta$.

`LeviSectionTraceStatement` asserts that for a finite set $\Omega$ of left compact types there is a finite $F\subset J$ with the following properties.

* For each $j,Q$ as above there is a real $C$ bounding every irreducible $K$-type multiplicity by $C$ times the dimension of the type. The same $C$ works for all complex $\nu,\eta$ and after extending by any twisted intertwiner at $\delta$ and applying any complex height twist.
* For any such intertwiner and twist and any Borel Haar measure, there is a distribution $D$ on smooth compactly supported twisted tests giving the integrated trace in every torsor chart. It satisfies `IsTraceOf` for a compact model in `LeviSection.models` at $j$.
* If $j\notin F$, then $D$ vanishes on every test in the sum of the left isotypic spaces indexed by $\Omega$.

The statement quantifies over the intertwiners. It leaves their construction and the expansion of a spectral transform in these characters separate.
