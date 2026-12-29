# Proof of toral coverage

`ToralCoverageProof.toralCoverage` (exported as `Langlands.Endoscopy.LieTrace.toralCoverage`)
proves `ToralCoverageStatement` from `Langlands.Endoscopy.LieTrace.ComparisonReduction`. Let
$F$ be a field of characteristic zero, $K$ an algebraic closure of $F$, and `A : DiagramPinned F K`
a group $G$ over $F$ with Galois pinning data over $K$. Let $z \in \mathfrak g(F)$ be regular in
the sense of `Regular` (`RationalLie.RegularTorus`): $z$ has nonzero Lie discriminant and its
centralizer is represented by a maximal $F$-torus $t : S \to G$. Then some regular toral
parameter $X$ (`ToralRegular X`, every root value nonzero) has $z$ in its rational locus
`stableToralClass A.pin X`.

This is the classical fact that a regular semisimple element is geometrically conjugate into
the Lie algebra of a fixed split maximal torus, where it avoids every root hyperplane. The proof
does not use the hypothesis `IsConnectedReductive A.group`. The geometric group
$G_K$ is connected reductive because the pinning data say so
(`A.pin.toSplitPinning.isConnectedReductive`).

## Centralizer lemmas

These are stated for a field $k$, a group $G$ over $k$ and a commutative group $T$ with a
homomorphism $i : T \to G$.

- `range_le_torusCentralizer`: the image of $i$ lies in its centralizer `torusCentralizer i`,
  because $T$ is commutative.
- `torusCentralizer_le_elementCentralizer`: for $t \in \operatorname{Lie} T$, the centralizer
  of $i$ fixes $i_*(t)$. Test the centralizer condition on the dual-number point of $T$
  defined by $t$.
- `torusCentralizer_eq`: if the centralizer of $i_*(t)$ is represented by $i$, then
  `torusCentralizer i = SubgroupFunctor.range i`. The two lemmas above give the two
  inclusions.
- `Lie.targetMap_comp_apply` in `CommutingSemisimpleTorus` gives $(f \circ j)_* = f_* \circ j_*$ on Lie kernels.

## No root vanishes when the centralizer is the torus

`root_ne_zero_of_isRepresentedBy`: let $p$ be a split pinning of a group $G$ over $K$, and
let $\tau \in \operatorname{Lie} T_p$. Suppose the centralizer of $p_*(\tau)$ is represented
by $p \circ f$ for some homomorphism $f$ into the pinned torus. Then
$d\alpha(\tau) \neq 0$ for every root $\alpha$. Suppose instead that $d\alpha(\tau) = 0$. The
root space of $\alpha$ is nonzero, so pick $w \neq 0$ in it. By `GeometricLie.toral_bracket`,
$[p_*(\tau), w] = d\alpha(\tau)\, w = 0$, so $w$ lies in the Lie algebra of the centralizer
(`Lie.mem_elementCentralizerLie_of_lie_eq_zero`). The centralizer is represented by $p \circ f$,
so $w$ lies in the image of $\operatorname{Lie}$ of the source
(`Lie.mem_range_targetMapLinear_iff`). That image has weight zero for $T_p$
(`Lie.targetMap_mem_weightSpace_zero`). Weight spaces of a split torus are independent
(`isInternal_weightSpace_of_isSplitTorus`), and $\alpha \neq 0$, so $w = 0$, a contradiction.

## The main argument

1. **$z$ is toral.** The element $z$ lies in the Lie algebra of its own centralizer
   (`Lie.mem_elementCentralizerLie_self`). That centralizer is represented by $t$, so
   $z = t_*(s)$ for some $s \in \operatorname{Lie} S$.
2. **Maximality over $K$.** By `torusCentralizer_eq`, $S$ is its own centralizer in $G$. Hence
   its base change $t_K : S_K \to G_K$ is a maximal torus
   (`isMaximalTorus_baseChange_of_torusCentralizer_eq`).
3. **Conjugacy.** $K$ is algebraically closed. $G_K$ is smooth and connected because it is
   connected reductive. So `maximalTorusConjugacy` gives a point $g_0 \in G_K(K)$ and an
   isomorphism $\varphi : S_K \cong T_p$ onto the pinned torus with
   $\operatorname{Int}(g_0) \circ t_K = p \circ \varphi$. Let $a \in G(K)$ be the corresponding
   geometric point, so that `GeometricLie.sectionOver K a = g_0`.
4. **The toral vector.** Let $\tau = \varphi_*(s_K)$, where $s_K$ is the extension of $s$ to
   $K$. Then `Lie.kernelFieldExtension_target` and the conjugacy identity give
   $\operatorname{Int}(g_0)_*(z_K) = p_*(\tau)$.
5. **Membership.** Let $X$ be the parameter $\chi \mapsto d\chi(\tau)$
   (`LocalExp.tangentValue`). Then $\tau$ has coordinates $X$, and
   `GeometricLie.kernelBaseChangeEquiv_symm_adjoint_extend` turns step 4 into
   $\operatorname{Ad}(a)\, z_K = p_*(\tau)$ under `Lie.kernelBaseChangeEquiv`. This is the
   defining condition of `stableToralClass A.pin X`. The argument follows the proof of
   `DiagramTorusRealization.mem`.
6. **Regularity.** The centralizer of $z_K$ is represented by $t_K$, since the base change of
   the centralizer of $z$ is the centralizer of $z_K$
   (`Lie.elementCentralizer_fieldBaseChange`, `IsRepresentedBy.baseChange`). Conjugating by
   $\operatorname{Int}(g_0)$ (`IsRepresentedBy.comp_iso`, `Lie.elementCentralizer_comap_iso`)
   shows that the centralizer of $p_*(\tau)$ is represented by
   $\operatorname{Int}(g_0) \circ t_K = p \circ \varphi$. So
   `root_ne_zero_of_isRepresentedBy` gives `ToralRegular X`.
