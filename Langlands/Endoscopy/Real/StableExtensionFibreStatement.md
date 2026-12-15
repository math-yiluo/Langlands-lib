# The extension fibre over a stable representation

`Langlands.Endoscopy.Real.StableExtensionFibreStatement` formulates the passage from containment and equivariance to a bijection and a single weighted character value. The module also proves the conditional evaluation lemma `HasStableExtensionFibre.evaluate`.

## Hypotheses

Let $G$ be a topological group, $A=\{1,a\}$ a discrete group of order two acting on $G$ by continuous automorphisms $\varphi$, and $q:C\to A$ a surjection from a finite abelian group. Fix a character $\eta$ of $\ker q$. Labels $\rho$ are complex characters of $C$ extending $\eta$.

Fix an irreducible unitary Hilbert representation $\pi$ of $G$ on $V$, stable under $a$ via a linear isometric equivalence $U$ satisfying $U\pi(g)=\pi(\varphi(a)g)U$. The input family consists of irreducible unitary Hilbert representations $R_\rho$ of $G\rtimes A$. For each label assume an isometric embedding of $\pi$ into the restriction of $R_\rho$. Assume `MatchesUpToEquivalence R`, so that replacing $\rho$ by $(\chi\circ q)\rho$ replaces $R_\rho$ up to continuous equivalence by its twist by the component character $\chi$.

## Conclusion

`IsPacketExtension π R ρ P` says that the representation $P$ by bounded operators on $V$ restricts exactly to $\pi$ and is continuously equivalent to $R_\rho$ on the whole semidirect product. The conclusion `HasStableExtensionFibre π R` has four parts.

1. There is at least one label.
2. Each label corresponds to exactly one $P$ in this relation. Equality here is equality of actions on $V$.
3. Every representation by bounded operators on $V$ extending $\pi$ corresponds to exactly one label. No continuity of the action or unitarity is imposed on this arbitrary extension.
4. Let $H\le G$ have the Borel measurable structure and a measure $\mu$. Let $f:G\to\mathbb C$ admit an ordinary trace for $\pi$ on $H$ in the sense of `HasTraceOn`. For each $r\in C$ there is exactly one complex number $z$ satisfying `HasPacketTerm π R H μ f r z`. This means that for some related pair $(\rho,P)$,

   $$z=\rho(r)\operatorname{tr}\!\left(\int_H f(g)\pi(g)P(1,q(r)^{-1})\,d\mu(g)\right),$$

   where `HasTwistedTraceOn` requires vectorwise integrability and a trace-class integrated operator. The formula uses the contragredient label at $r^{-1}$.

The evaluation lemma assumes this conclusion and `CosetTraceTwistStatement`. Given $z$ satisfying the term relation, the same ordinary trace hypothesis and **any** bounded extension $P$, it obtains the label from part 3. Lean applies the trace comparison to $P$ twice with the trivial character and identity equivalence to obtain the twisted trace. Part 4 identifies the resulting weighted trace with $z$.

## Origin and scope

This is a derived comparison for Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, arXiv:2410.13504v3, Appendix E.1, pp. 195–197, especially (ECR) items (5)–(6) and the argument following them. Source `agikms-2410-13504-v3-pdf`, SHA-256 `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`. Containment and the coset convention come from Kaletha and Mezo, arXiv:2605.06922v1, §5.2, (5.2.5), and §6.1, (6.1.1), pp. 33–38. Source `kaletha-mezo-2605-06922-v1-pdf`, SHA-256 `30ef61d5cb8797556d41b801b90eb2ce0f7bc05b1f7c6ea03c39b378290b2a2e`.

The comparison combines index-two multiplicity one, transport to the fixed space, extension of characters across the component sequence and the character comparison for arbitrary bounded extensions. The application to even special orthogonal groups still requires the component sequence, stability of the connected packet members, the normalized equivariant family with the specified containment, the ordinary trace theorem for the tests in question and the endoscopic character identity itself.
