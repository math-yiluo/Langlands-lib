# The two evaluations on strongly regular generators

`Langlands.Endoscopy.Weighted.RegularSupportIdentity Regular endoscopic transferred`
means $E_i(x)=T_i(x)$ for every $i$ and every $x$ of type `Regular i`.
The index may include the ambient group, Levi, unramified elliptic Levi
datum and choices of auxiliary data and measures. For use in descent it
must range over the required induced data as well. Each fibre can thus use
its own space of strongly regular stable orbital generators. The order
of the two evaluations follows Mœglin–Waldspurger II.4.4. The predicate by
itself imposes no regularity, linearity or exhaustiveness condition.

## Pointwise formulas

For the group formula fix a strongly $\widetilde G$-regular semisimple
parameter $\gamma$ on the endoscopic Levi side. Waldspurger §2.5 tests
regularity by the geometric class mapping under the torus correspondence.
On the twisted side §2.4 requires an abelian full centralizer in $G$ with
torus identity component. After choosing the central twist in §3.3, use
the same parameter for all induced stable functions by pullback.

* `endoscopicRegularSum` takes the [elliptic lifts](EndoscopicLifts.md)
  and the pulled back stable values. It computes
  $E=\sum_q i(q)s_{M'}^{\widetilde G[q]}(\gamma)$. These values include
  the proper endoscopic subtractions in the recursion of §3.4.
* `MatchingRepresentatives B M locus δ` requires the representatives to
  belong to the given matching locus, meet each rational $M$-conjugacy
  class there and give distinct classes. Here `B` is the ambient
  [twisted space of points](../TwistedSpace.md) and `M` the subgroup of
  rational Levi points. If no rational class matches, the indexing type
  must be empty. This case cannot be handled by requiring a rational
  basepoint in every fibre.
* `transferredRegularSum` computes
  $$
    T=\sum_{r\in R}\frac{\Delta(\gamma,\delta_r)J(\delta_r)}
      {[Z_G(\delta_r)(F):G_{\delta_r}(F)]}.
  $$
  `B.centralizer` gives the full rational centralizer. Supply the rational
  points of the algebraic identity component for `connected`. The index is
  taken in the full centralizer. It is unrelated to connected components of
  the topological space of local points. `J` includes the square root of
  the absolute discriminant, the integral on the connected centralizer
  quotient, the character, the weight and the hyperspecial test. The ambient
  hyperspecial subgroup has mass one. Transport the torus measure locally
  as in §2.8. The normalized transfer factor omits $\Delta_{IV}$. The
  component divisor occurs exactly once.

`RegularSummands` groups these inputs at a fixed parameter. It requires
containment and finite index for the supplied connected subgroup and a
nonzero factor on each matching representative. The functions
`RegularSummands.endoscopic` and `RegularSummands.transferred` evaluate
the two formulas when the respective index types have finite enumerations.
These are definitions for supplied data. They do not construct the matching
locus, identity component, transfer factors, orbital integrals or stable
recursion, nor assert the equality for arbitrary such inputs.

## Scope of the comparison

The application to II.4.4 starts with a twisted hyperspecial space, a Levi
in good position and an elliptic unramified datum. The local bound in
I.6.1 (Hyp), imposed in II.4.1, is $p>N(G)e_F+1$ with $e_F$ the
ramification index, as in Waldspurger §2.1. Comparing the formulas with
distribution evaluations requires compatibility of the auxiliary lifts,
normalizations and measures. In particular I.2.4 at the Levi gives a
factor $d(\theta_M^*)^{1/2}$ in front of the transfer and uses the
**Levi** component index. Identification with $T$ requires the determinant
absolute value to be one and comparison of those centralizers. Neither is
built into the definition. Extension from generators to arbitrary stable
geometric distributions is a further assertion.

## Sources

* J.-L. Waldspurger, *À propos du lemme fondamental pondéré tordu*,
  `waldspurger-2009-twisted-weighted-fl`, SHA-256
  `dd496bd6ad951eae5585496abe3d46ecff353f4ba1888c4400ac5ad39cc9a647`,
  §2.1 pp. 120–122, §§2.4–2.8 pp. 123–128, §§3.3–3.5 pp. 137–139.
* C. Mœglin and J.-L. Waldspurger, *Stabilisation de la formule des traces
  tordue*, vol. 1, `moeglin-waldspurger-2016-twisted-stabilization-1`,
  SHA-256 `2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`,
  I.2.4 p. 35, I.6.1 pp. 156–157, II.4.1 p. 300, II.4.2–4 pp. 303–304.
