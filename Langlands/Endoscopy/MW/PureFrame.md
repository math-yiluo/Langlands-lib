# A frame from a family of pure inner forms

The formulas come from C. Mœglin and J.-L. Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1 (2016), I.1.11, pp. 16–17, especially the definitions of $\phi_{p,q}$ and $\nabla_{p,q}$ on p. 17 (`moeglin-waldspurger-2016-twisted-stabilization-1`, PDF SHA-256 `2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`). We separate their group construction with trivial twisting automorphism from the twisted space construction. The target uses the [ordinary frame](../../Stabilization/Geometric/Frame.md).

Fix a characteristic-zero field $F$ and a component $A$ with group $G$ and simply connected cover $S$ of its derived group. Write $\pi:S\to G$ for the composite. A `PureChart A p` supplies a component $B$ with identifications $e:G_B\to G$ and $s:S_B\to S$ over the algebraic closure, compatible with the projections. For each $\sigma$ the discrepancies $e\,\sigma(e)^{-1}$ and $s\,\sigma(s)^{-1}$ are conjugation by $\pi(p_\sigma)$ and $p_\sigma$ respectively. The equations are imposed on all test schemes over the cover. `RealPureChartStatement` is the existence assertion for a single continuous simply connected cocycle over $\mathbb R$, with continuity expressed by local constancy.

`PureFrameStatement` uses a family of simply connected cocycles $p_i$ which maps bijectively to the image of $H^1(F,S)$ in $H^1(F,G)$. Given a chart for each $p_i$, it asserts the existence of a frame with the explicit formulas
\[
  \psi_{ij}=e_i^{-1}e_j,\qquad
  \psi_{ij,\mathrm{sc}}=s_i^{-1}s_j,\qquad
  u_{ij}(\sigma)=s_i^{-1}\big(p_j(\sigma)p_i(\sigma)^{-1}\big).
\]
The conclusion includes the cocycle law for $u_{ij}$ and bijective enumeration of the projected classes from **every** $B_i$. The assembly statement allows an arbitrary index type in `Type` and uses no finiteness or local field hypothesis. Finiteness is additionally needed to form a `MultipleGroup`. The existence and assembly assertions are separate.
