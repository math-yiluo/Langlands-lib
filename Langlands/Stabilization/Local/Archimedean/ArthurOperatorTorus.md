# Conjugation by the torus

## Purpose

This module provides the symmetry used in the proof of the Proposition of
Mœglin–Waldspurger IX.1.3. Here $\mathfrak h$ is a split Cartan subalgebra of a
finite-dimensional complex Lie algebra $\mathfrak g$, $\sigma_0$ is an automorphism
normalizing $\mathfrak h$, and $\tau(W)$, $W\in\mathfrak h$, is an automorphism acting on each
weight space $\mathfrak g_\chi$ by $\exp\chi(W)$ (`IsWeightExponential`). The twists of the
torus are $\sigma_X=\tau(X)\circ\sigma_0$. Conjugating by $\tau(W)$ turns $\sigma_X$ into
$\sigma_{X+W-\sigma_0W}$. The extension $\tilde\tau(W)$ of $\tau(W)$ to $U(\mathfrak g)$
intertwines the Harish-Chandra maps $\Gamma_{\sigma_X}$ and $\Gamma_{\sigma_{X+W-\sigma_0W}}$
and leaves Arthur's constants $c^G_M$ unchanged.

## Source

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2, identifier
`moeglin-waldspurger-2016-twisted-stabilization-2`, IX.1.5, relation (10), printed p. 992
(PDF p. 432), and IX.1.6, printed p. 993 (PDF p. 433). The proof of the relation (10) there
conjugates the expansion $V=\sum a_{k,l}(\gamma,V)\Gamma_\gamma(Y_k\otimes H_l)$ by
$\mathrm{ad}\,t$. IX.1.6 uses that the projection $Y\mapsto\mu_{\tilde P}(Y)$ is equivariant
for the adjoint action of the torus. This module proves both facts for the automorphisms
$\tau(W)$.

## Contents

Namespace `Langlands.Stabilization.Local.Archimedean.TwistedTorus`.

- `mem_iSup_weightSpace`, `linearMap_ext_weightSpace`: $\mathfrak g$ is the sum of its weight
  spaces, so two linear maps on $\mathfrak g$ that agree on every nonzero weight space are
  equal.
- `torus_mul`, `torus_zero`, `torus_neg_apply`: $\tau(A)\tau(B)=\tau(A+B)$, $\tau(0)=1$ and
  $\tau(W)\tau(-W)=1$.
- `torus_comp_twist` gives $\tau(W)\circ\sigma_X=\sigma_{X+W-\sigma_0W}\circ\tau(W)$.
  For $y\in\mathfrak g_\chi$, put $\beta=\sigma_0\chi=\chi\circ\sigma_0^{-1}$.
  Since $\sigma_0y\in\mathfrak g_\beta$, the left side sends $y$ to
  $\exp\big(\beta(X)+\beta(W)\big)\sigma_0y$. The right side first multiplies $y$
  by $\exp\chi(W)$ and gives the same result because $\beta(\sigma_0W)=\chi(W)$,
  so
  $$
    \chi(W)+\beta(X+W-\sigma_0W)
      =\chi(W)+\beta(X)+\beta(W)-\chi(W)
      =\beta(X)+\beta(W).
  $$
- `isRegularTwist_conj`: if $\sigma_X$ is regular, so is $\sigma_{X+W-\sigma_0W}$.
- `torus_mem_rootSubmodule`, `torusRoot`, `torusRoot_apply`, `torus_le_comap_biSup`:
  $\tau(W)$ preserves the sum $\mathfrak q$ of the root spaces and every sum of weight
  spaces. `torusRoot τ hτ W` is the restriction of $\tau(W)$ to $\mathfrak q$.
- `envelopingMap_twistedCommutator_conj`, `lift_envelopingMap_conj`,
  `symmetricHarishChandraMap_conj`: if $g\sigma=\sigma'g$, $g$ fixes $\mathfrak h$ and
  $\rho=g|_{\mathfrak q}$, then
  $\Gamma_{\sigma'}\circ(\mathrm{Tens}(\rho)\otimes1)=\tilde g\circ\Gamma_\sigma$ on
  $\mathrm{Sym}(\mathfrak q)\otimes\mathrm{Sym}(\mathfrak h)$.
- `rootTensorEnveloping_tensMap`: the map from the tensor algebra of $\mathfrak q$ to
  $U(\mathfrak g)$ intertwines $\mathrm{Tens}(\rho)$ and $\tilde g$.
- `envelopingMap_abelianEnveloping`, `envelopingMap_mem_generatorRightIdeal`,
  `envelopingMap_mem_generatedEnveloping`, `envelopingMap_mem_oppositeComponent`,
  `isArthurDecomposition_envelopingMap`: an automorphism that preserves $\mathfrak p_1$ and
  $\mathfrak u_{\bar P}$ and fixes $\mathfrak a$ maps each of the three summands of the
  decomposition $U(\mathfrak g)=\mathfrak p_1U(\mathfrak g)\oplus
  \mathrm{Sym}(\mathfrak a)U_{\bar P}\mathfrak u_{\bar P}\oplus\mathrm{Sym}(\mathfrak a)$ into
  itself. So it does not change the $\mathrm{Sym}(\mathfrak a)$-component $\mu_{\tilde P}$.
- `arthurConstant_envelopingMap`: for such an automorphism,
  $c^G_M(\tilde gY)=c^G_M(Y)$. The components are unique (`ArthurCasimir.unique_of_hAD`,
  from `ArthurDecompositionStatement`).
- `form_torus`, `torus_mem_m₁`: $B(\tau(W)x,h)=B(x,h)$ for $h\in\mathfrak h$, and $\tau(W)$
  preserves $\mathfrak m_1$.
- `arthurConstant_torus`: $c^G_M(\tilde\tau(W)Y)=c^G_M(Y)$. The automorphism $\tau(W)$
  preserves $\mathfrak p_1=\mathfrak m_1+\sum\mathfrak g_\chi$ and
  $\mathfrak u_{\bar P}=\sum\mathfrak g_\chi$, and it fixes $\mathfrak a\subseteq\mathfrak h$.

## Dependencies

All in the same directory:

- `TwistedTorusRoots.lean`: `twistWeight`, `cartanTwist`, `torus_apply_cartan`, `twist_mem`.
- `HarishChandraMap.lean`, `HarishChandraShiftedMap.lean` and
  `HarishChandraLimitInvariance.lean`: `symmetricHarishChandraMap`, `hcSymMapOf`,
  `envelopingMap`.
- `ArthurCoefficient.lean`: the fields `RealLeviDatum.P₁_eq` and `RealLeviDatum.V_eq`.
- `ArthurProjection.lean`: `IsArthurDecomposition`, `arthurProjection`,
  `ArthurDecompositionStatement`, proved as `arthurDecomposition` in
  `ArthurDecomposition.lean`.
- `ArthurCasimirProjection.lean` and `ArthurCasimirChambers.lean`: `unique_of_hAD`,
  `arthurProjection_eq`, `mem_m₁_iff`.
