# Galois twists of isomorphisms of tori over the algebraic closure

The module `Langlands.Stabilization.Elliptic.AdmissibleGaloisTwist` defines the Galois conjugate $\sigma(f)$ of an isomorphism $f$ between base changes to $\bar F$ of two tori over $F$. It proves that $\sigma(f)$ intertwines the Galois actions on cocharacters, and that the twist of an admissible isomorphism (`AdmissibleVia`) is again admissible. All declarations are in the namespace `Langlands.Stabilization.Elliptic.AdmissibleGaloisTwist`.

Notation: $F$ is a field, $K=\bar F$ is `AlgebraicClosure F`, and $b$ is `algebraBaseMap F K`, the map $\operatorname{Spec}\bar F\to\operatorname{Spec}F$. For $\sigma\in\operatorname{Aut}(\bar F/F)$, `galoisBaseMap F K σ` is the automorphism $\operatorname{Spec}\sigma$ of $\operatorname{Spec}\bar F$, and `galoisBaseMap_over F K σ` says that it lies over $\operatorname{Spec}F$. For a group scheme $H$ over $F$, `descentBaseChangeIso b a ha H` of `Langlands.GroupScheme.CocharacterTransport` is the canonical isomorphism from the base change along $a$ of $H_{\bar F}$ to $H_{\bar F}$. On $\bar F$-points, $\sigma(f)$ is $\sigma\circ f\circ\sigma^{-1}$.

## Twists

- `groupIso f` is an isomorphism of commutative group schemes, viewed as an isomorphism of the underlying group schemes.
- `descentTwist b a ha φ` is defined for a homomorphism $\varphi:H_{S'}\to H'_{S'}$ of base changes along $b:S'\to S$ and a descent datum $a:S'\to S'$ over $S$. It is the composite of the inverse of `descentBaseChangeIso b a ha H`, the base change $a^*\varphi$ and `descentBaseChangeIso b a ha H'`; `descentTwist_def` records this composite. `descentTwistIso` is the same construction for isomorphisms. Its inverse laws follow from functoriality of $a^*$ and the inverse laws of the two descent isomorphisms.
- Let $T$ and $T'$ be commutative group schemes over $F$ and $f:T_{\bar F}\cong T'_{\bar F}$. Then `twistGroupIso σ f` is `descentTwistIso` along `galoisBaseMap F K σ` applied to `groupIso f`. `twistIso σ f` is the same isomorphism of commutative group schemes. By `groupHom_twistIso_hom`, its underlying homomorphism is `descentTwist` of the homomorphism underlying $f$; the proof is `rfl`.

## Galois action on cocharacters

`galoisRepresentation_comp_twistIso` says that $\sigma\cdot(f\circ\nu)=\sigma(f)\circ(\sigma\cdot\nu)$ for every cocharacter $\nu$ of $T_{\bar F}$. Here $\sigma\cdot$ is the Galois action `cocharacterLattice.galoisRepresentation F K`, which is defined through `transportCocharacter`. The proof unfolds `transportCocharacter` and `descentTwist`, uses that base change along $\operatorname{Spec}\sigma$ preserves composition, and cancels a descent isomorphism against its inverse.

For choices $b$ of $H$ and $a$ of $G$ (`Choice`), `dualPullback_twistIso` gives dual pullback (`dualPullback`) along the twist:
$$\texttt{dualPullback}\ b\ a\ \sigma(f)\ z=\bigl(\texttt{dualPullback}\ b\ a\ f\ (z\circ\sigma_a)\bigr)\circ\sigma_b^{-1}.$$
Here $z$ is a point of the dual torus (`TorusDualPoints a`, a character of the cocharacter lattice), and $\sigma_a$ is `torusAction a σ`. It follows from the previous lemma and `Representation.self_inv_apply`.

## Admissibility of the twist

Assume `[NumberField F]`. Let `M : DualModel F G L` and `A : EllipticTriple F L`, with choices `b : Choice F A.H` and `a : Choice F G`. `admissibleVia_twistIso` says: if `AdmissibleVia M A b a f x` holds, then `AdmissibleVia M A b a (twistIso σ f) x'` holds for some $x'$. The proof takes $x'=g_a\,x\,g_b^{-1}$, where $g_a$ and $g_b$ come from the last clause of `IsDualEmbedding` for `M.isDual a` and for `A.model.isDual b`. That clause provides $(g_a,\sigma)$ in `L.group` with $g_a\,j_a(w)\,g_a^{-1}=j_a(w\circ\sigma_a^{-1})$ for all $w$. Likewise it provides $(g_b,\sigma)$ in the subgroup `A.D` with the same identity for $j_b$; by `A.D.le`, $(g_b,\sigma)$ also lies in `L.group`.

- The first condition of `AdmissibleVia`, $(x',1)\in$ `L.group`, holds because $(x',1)$ is the product $(g_a,\sigma)(x,1)(g_b,\sigma)^{-1}$.
- For the second condition, put $w=z\circ\sigma_a$. Then `dualPullback_twistIso` and the identity for $g_b$ turn the left side into $g_a\bigl(x\,j_b(\texttt{dualPullback}\ b\ a\ f\ w)\,x^{-1}\bigr)g_a^{-1}$. The admissibility of $f$ at $w$ and the identity for $g_a$ show that this equals $j_a(z)$.
