# Rational transport of centralizer tori along an inner identification

Over a perfect field, an inner identification whose geometric isomorphism satisfies `Singular.IsInnerGeometric` transports the centralizer torus of a strongly regular rational point to that of a corresponding rational point by an isomorphism defined over the ground field. The proof is in the namespace `Langlands.Stabilization.Elliptic.InnerTorusTransport`.

## Mathematics

Let $F$ be a perfect field with algebraic closure $\bar F$, and let $J$, $G$ be group schemes over $F$. Let $\psi : J_{\bar F} \to G_{\bar F}$ be an isomorphism such that for every $\sigma \in \operatorname{Gal}(\bar F/F)$ the conjugate ${}^\sigma\psi$ equals $\operatorname{Int}(u_\sigma) \circ \psi$ for some $u_\sigma \in G(\bar F)$. Let $e_J \in J(F)$ and $e_G \in G(F)$ be rational points whose centralizers are represented by tori $i_J : T_J \to J$ and $i_G : T_G \to G$, with $e_J = i_J(t_J)$ and $e_G = i_G(t_G)$. Suppose $g \in G(\bar F)$ satisfies $g\,\psi(e_J)\,g^{-1} = e_G$. Then $\operatorname{Int}(g) \circ \psi$ maps the centralizer of $e_J$ onto the centralizer of $e_G$, so it induces an isomorphism $\theta : T_{J,\bar F} \to T_{G,\bar F}$ with $i_G \circ \theta = \operatorname{Int}(g) \circ \psi \circ i_J$. This $\theta$ is Galois-equivariant: ${}^\sigma\theta$ is induced by $\operatorname{Int}({}^\sigma g\, u_\sigma) \circ \psi$, and $m = {}^\sigma g\, u_\sigma\, g^{-1}$ centralizes $e_G$, so $m$ lies in the torus $T_G(\bar F)$. Since $T_G$ is commutative, conjugation by $m$ is trivial on $T_G$, so ${}^\sigma\theta = \theta$. By Galois descent $\theta$ comes from an isomorphism $T_J \cong T_G$ over $F$, and it takes $t_J$ to $t_G$.

This is the standard argument showing that an inner twisting transports the centralizer of a strongly regular element over $F$. The rest of this page describes the Lean proof, which follows it.

## The Lean proof

Isomorphisms over the cover are `LocalGroupIso`s: families of group isomorphisms on the points of test schemes over $B$ equipped with a point of the cover $U$, natural in the test scheme. The base change of such a family is `LocalGroupIso.toBaseChangeIso`.

### Section `General`: the twist hypothesis on points

Write $U$ for the cover $b : S \to B$ viewed as an object over $B$, and let $e$ be a `LocalGroupIso G₁ G₂ (Over.mk b)`. The map $a : S \to S$ is an endomorphism over $B$, so $b \circ a = b$ (Lean `a ≫ b = b`). In the Galois application $a$ is `galoisBaseMap F K σ`.

- `baseChangePointsEquiv_constantPoint` computes a constant point of a base change on the points over the cover.
- `translate_points` expresses, on points, the conjugate of `e.toBaseChangeIso` along $a$ as $e$ evaluated at the translated cover point `baseChangeTestPoint T ≫ coverMap b a ha`. It uses `LocalGroupIso.compatible_left`, the naturality of $e$ and `LocalGroupIso.testPoint_descent` of `Langlands.GroupScheme.Descent.LocalGaloisInvariant`.
- `translate_eq_conj` assumes `HomConjugate` relates the base-changed isomorphism to its conjugate along $a$, as `Singular.IsInnerGeometric` requires for each Galois automorphism. By `homConjugate_iff_points` in `Langlands.GroupScheme.HomConjugacy`, there is a point $v \in G_2(U)$ whose pullback along each canonical test point $c$ conjugates the original evaluation to the translated one. Explicitly, $e_{a\circ c}(w) = (c^*v)\,e_c(w)\,(c^*v)^{-1}$, where $c^*v$ is `c ≫ v`. The proof substitutes `e.toBaseChangeIso` for the explicit isomorphism `φ` using `hφ : φ = e.toBaseChangeIso`.
- `translate_eq_conj_comp` extends this formula to any cover point $c : Z \to U$. Regard the underlying scheme of $Z$ as a scheme $T$ over $S$ via `c.left`. Composing this structure map with $b$ recovers the structure map of $Z$ over $B$. The identity on underlying schemes therefore gives an isomorphism `(Over.map b).obj T ≅ Z` that identifies the canonical test point of $T$ with $c$. Naturality of $e$ along this isomorphism gives the formula at $c$.

### Section `Torus`: the isomorphism of tori over the cover

- `pointsHom f Z` is composition with a homomorphism `f` on `Z`-points. `carrier_pointCentralizer` and `range_pointsHom_of_isRepresentedBy` identify the image of a representative of `pointCentralizer x` with the centralizer of the point `toUnit Z ≫ x`. `injective_pointsHom_of_mono` gives injectivity from the monomorphism in `IsRepresentedBy`.
- `map_centralizer_singleton`: a group isomorphism maps the centralizer of $a$ onto the centralizer of its image.
- `conjAt ψ g c` is $\psi$ at the cover point $c$ followed by conjugation by $c^*g$. `conjAt_toUnit` shows that it sends $e_J$ to $e_G$, and `map_range_conjAt` shows that it maps the image of $T_J$ onto the image of $T_G$.
- `torusAt` is the resulting isomorphism on $Z$-points of the tori. `torusAt_comp` states $i_G(\theta(t)) = (c^*g)\,\psi_c(i_J(t))\,(c^*g)^{-1}$.
- `torusIso` assembles these into a `LocalGroupIso Ty.toGrp Tr.toGrp U`.
- `torusIso_isInvariant`: if $\psi$ at translated cover points equals $\psi$ conjugated by a point $v$, then `torusIso` is invariant under the translation (`LocalGroupIso.IsInvariant`). The proof follows the argument above. The element $m$ centralizes $e_G$, so it lies in the image of $T_G$. Since $T_G$ is commutative, conjugation by $m$ fixes the image of $\theta(s)$ (`mul_inv_cancel_comm`).

### Section `Field`: descent to the ground field

- `toUnit_comp_injective`: a rational point is determined by its image over $\bar F$. This holds because `algebraBaseMap F K` is an epimorphism.
- `exists_torusIso` (with `[IsGalois F K]`, where `K` is `AlgebraicClosure F`): for $\psi$ satisfying `Singular.IsInnerGeometric`, tori $T_J$, $T_G$ affine over the base representing the centralizers of $e_J$, $e_G$, and $g$ with $g\,\psi(e_J)\,g^{-1} = e_G$, there is an isomorphism `i : Ty.toGrp ≅ Tr.toGrp` with `ty ≫ i.hom.hom.hom = tr` that agrees with $\operatorname{Int}(g) \circ \psi$ on $\bar F$-points. It applies `LocalGroupIso.galoisDescendIso` to `torusIso`, with invariance from `translate_eq_conj`, `translate_eq_conj_comp` and `torusIso_isInvariant`, and computes the descended isomorphism with `LocalGroupIso.comp_galoisDescendIso_hom`.
- `exists_torusIso_of_inner` (with `[PerfectField F]`, so that the algebraic closure is Galois): the same for an `InnerIdentification J G` whose isomorphism satisfies `Singular.IsInnerGeometric`, strongly regular representatives `y : StrongRepresentative F J` and `r : StrongRepresentative F G`, and `g : Lie.AffinePoints G K` with $g\,\psi(y)\,g^{-1} = r$ over $\bar F$. It gives `i : y.a.torus ≅ r.a.torus` with `rationalPoints.map (groupHom i.hom) y.t = r.t`, and the formula for `affinePointsTarget` of `groupHom i.hom ≫ r.a.inclusion` on $\bar F$-points. The tori are affine over the base by `IsTorus.isConnectedReductive_of_fieldSplitting`. The centralizer hypotheses are the fields `y.centralizer` and `r.centralizer`. The commutative isomorphism is `RationalCentralizer.commIso`.
