# Galois twists of isomorphisms of tori over the algebraic closure

For a `GaloisEllipticTriple`, `GaloisTransfer.AdmissibleGaloisTwist.admissibleVia_twistIso` shows that the Galois twist $\sigma(f)$ of an admissible torus isomorphism $f$ is admissible. The [twist and its action on cocharacters](../AdmissibleGaloisTwist.md) are defined over any field in `Langlands.Stabilization.Elliptic.AdmissibleGaloisTwist`.

Notation: $F$ is a field, $K=\bar F$ is `AlgebraicClosure F`, and $b$ is `algebraBaseMap F K`, the map $\operatorname{Spec}\bar F\to\operatorname{Spec}F$. For $\sigma\in\operatorname{Aut}(\bar F/F)$, `galoisBaseMap F K σ` is the automorphism $\operatorname{Spec}\sigma$ of $\operatorname{Spec}\bar F$, and `galoisBaseMap_over F K σ` says that it lies over $\operatorname{Spec}F$. For a group scheme $H$ over $F$, `descentBaseChangeIso b a ha H` of `Langlands.GroupScheme.CocharacterTransport` is the canonical isomorphism from the base change along $a$ of $H_{\bar F}$ to $H_{\bar F}$. On $\bar F$-points, $\sigma(f)$ is $\sigma\circ f\circ\sigma^{-1}$.

## Admissibility of the twist

Assume `[NumberField F]`. Let `M : DualModel F G L` and `A : GaloisEllipticTriple F L`, with choices `b : Choice F A.H` and `a : Choice F G`. `admissibleVia_twistIso` says: if `AdmissibleVia M A b a f x` holds, then `AdmissibleVia M A b a (twistIso σ f) x'` holds for some $x'$. The proof takes $x'=g_a\,x\,g_b^{-1}$. Here $g_a$ comes from the last clause of `IsDualEmbedding` for `M.isDual a`, which provides $(g_a,\sigma)$ in `L.group` with $g_a\,j_a(w)\,g_a^{-1}=j_a(w\circ\sigma_a^{-1})$ for all $w$. The element $g_b$ comes from `GaloisEllipticTriple.exists_lift_embed`, which provides a lift $(g_b,\sigma)$ of $\sigma$ in the extension `A.D.group` with the same identity for $j_b$; by `A.D.le`, $(g_b,\sigma)$ also lies in `L.group`. Only this one lift of $\sigma$ is used, so no section of the extension over the Galois group is needed.

- The first condition of `AdmissibleVia`, $(x',1)\in$ `L.group`, holds because $(x',1)$ is the product $(g_a,\sigma)(x,1)(g_b,\sigma)^{-1}$.
- For the second condition, put $w=z\circ\sigma_a$. Then `dualPullback_twistIso` and the identity for $g_b$ turn the left side into $g_a\bigl(x\,j_b(\texttt{dualPullback}\ b\ a\ f\ w)\,x^{-1}\bigr)g_a^{-1}$. The admissibility of $f$ at $w$ and the identity for $g_a$ show that this equals $j_a(z)$.
