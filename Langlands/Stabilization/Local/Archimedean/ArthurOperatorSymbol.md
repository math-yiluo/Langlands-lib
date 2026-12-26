# The symbol of Arthur's operator along the twisted torus

## Purpose

This module sets up the symbol of Arthur's operator $\delta^G_M(\gamma,z)$ in a form that does
not depend on the basis $Y$ of the symmetric tensors $\mathrm{Sym}(\mathfrak q)$ of the root
part $\mathfrak q$. Here $z$ is central in $U(\mathfrak g)$, $\sigma_X=\tau(X)\circ\sigma_0$
runs over the twisted torus, and $\mathfrak q$ is the sum of the root spaces. At a regular
twist $\sigma$ the Harish-Chandra map
$\Gamma_\sigma:\mathrm{Sym}(\mathfrak q)\otimes\mathrm{Sym}(\mathfrak h)\to U(\mathfrak g)$
is bijective (`harishChandraMap_isomorphism`). So every expansion
$z=\sum_{k,l}a_{k,l}\Gamma_\sigma(Y_k\otimes B_l)$ comes from the unique preimage
$\Gamma_\sigma^{-1}(z)$, and the symbol $\sum_{k,l}c^G_M(Y_k)a_{k,l}B_l$ of the target
statement (`RealLeviDatum.arthurSymbol`) is the image of $\Gamma_\sigma^{-1}(z)$ under the
linear map $y\otimes b\mapsto c^G_M(y)\,b$.

The module proves three facts about the symbol along the twisted torus:

- Its coordinates are supported in a fixed finite set.
- It is invariant under $X\mapsto X+W-\sigma_0W$.
- It is given by explicit coordinates $s_l(X)$.

It also constructs a basis of $\mathrm{Sym}(\mathfrak q)$ normalized as in MW IX.1.5:
$Y_{k_0}=1$, and every other $Y_k$ has constant term $0$.

## Source

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2, identifier
`moeglin-waldspurger-2016-twisted-stabilization-2`, IX.1.6, formula (1), printed p. 993
(PDF p. 433): $\delta^G_M(\gamma,z)=\sum_{k\ge1,l\ge0}c^G_M(Y_k)\,a_{k,l}(\gamma,z)\,
\partial_{H_l,\star}(\gamma)$. The end of IX.1.5 (p. 992) notes that only finitely many
coefficient functions $\gamma\mapsto a_{k,l}(\gamma,V)$ are nonzero. Here this finiteness is
proved directly: the preimages $\Gamma_\sigma^{-1}(z)$ come from one polynomial family.

## Contents

Namespace `Langlands.Stabilization.Local.Archimedean.TwistedTorus`.

- `apply_eq_sum_repr`: $g(t)=\sum_{p\in P}(b.\mathrm{repr}\,t)_p\,g(b_p)$ for a linear map $g$
  and a finite set $P$ containing the support of the coordinates of $t$.
- `support_repr_map_subset`: the coordinates of $g(t)$ are then supported in the union of the
  supports of the coordinates of the $g(b_p)$.
- `hcPreimage H σ V`: a preimage of $V$ under $\Gamma_\sigma$ (`Function.invFun`).
  `symmetricHarishChandraMap_hcPreimage` and `hcPreimage_eq` show that it is the preimage
  when $\sigma$ is a regular twist.
- `isHarishChandraExpansion_repr_hcPreimage`: the coordinates of $\Gamma_\sigma^{-1}(V)$ in
  the basis $Y\otimes B$ form a Harish-Chandra expansion of $V$ (`IsHarishChandraExpansion`).
- `exists_finset_support_hcPreimage`: there is a finite set $P$ of indices containing the
  support of the coordinates of $\Gamma_\sigma^{-1}(V)$ for every regular twist $\sigma$.
  Proof: `exists_polyFamily_preimage` gives a polynomial family $u$ of preimages, and
  `transportFamily_mem_polyFamilies` with `Langlands.Algebra.exists_sum_of_mem_polyFamilies`
  writes the transported family as $\sum_ip_i(\cdot)\,m_i$ with fixed vectors $m_i$. At a
  regular $\sigma$, the value of this family at the inverse of $\sigma-1$ on $\mathfrak q$
  (`ArthurCasimir.twistInverse`) is a preimage of $V$
  (`symmetricHarishChandraMap_transportFamily`), hence equals $\Gamma_\sigma^{-1}(V)$. So
  $P$ can be taken to be the union of the supports of the $m_i$.
- `symbolForm`: $y\mapsto c^G_M(y)$ on $\mathrm{Sym}(\mathfrak q)$, through the linear form
  `ArthurCasimir.arthurConstantLinear`. `symbolMap`: $y\otimes b\mapsto c^G_M(y)\,b$, with
  `symbolMap_tmul`.
- `arthurSymbol_eq_symbolMap`, `arthurSymbol_eq_hcPreimage`: Arthur's symbol of a
  combination $a$ is the symbol map of $\sum a_{k,l}Y_k\otimes B_l$. At a regular twist it is
  therefore the symbol map of $\Gamma_\sigma^{-1}(V)$ for every expansion $a$ of $V$
  (`eq_repr_of_isHarishChandraExpansion`).
- `symbolMap_map_torusRoot`: the symbol map is unchanged by
  $\mathrm{Tens}(\tau(W)|_{\mathfrak q})\otimes1$. This combines
  `rootTensorEnveloping_tensMap` and `arthurConstant_torus`.
- `symbolMap_hcPreimage_torus`: for central $z$ and regular $\sigma_X$, the symbol map of
  $\Gamma_{\sigma_{X+W-\sigma_0W}}^{-1}(z)$ equals that of $\Gamma_{\sigma_X}^{-1}(z)$.
  Proof: by `symmetricHarishChandraMap_conj` with `torus_comp_twist`,
  $\Gamma_{\sigma_{X+W-\sigma_0W}}$ maps
  $(\mathrm{Tens}(\tau(W)|_{\mathfrak q})\otimes1)\,\Gamma_{\sigma_X}^{-1}(z)$ to
  $\tilde\tau(W)z$. This equals $z$ by `envelopingMap_eq_self_of_commute`, since $z$
  commutes with $\mathfrak h$. Regularity is kept by `isRegularTwist_conj`.
- `symbolCoeff D hC ν σ₀ τ z B l X`: the coordinate $s_l(X)$ of the symbol of $z$ at
  $\sigma_X$ in the basis $B$.
  - `exists_finset_symbolCoeff`: a finite set $T$ with symbol $=\sum_{l\in T}s_l(X)B_l$ at
    every regular $\sigma_X$.
  - `symbolCoeff_eq_sum`: $s_l(X)$ through the coordinates of $\Gamma_{\sigma_X}^{-1}(z)$ in
    any basis $Y\otimes B'$.
- `symmetricOne` uses `ArthurCasimir.one_mem_symmetricTensors` from
  [ArthurCasimirReduction](ArthurCasimirReduction.md) for the unit tensor.
- `constantTerm`, `constantTerm_one` and `unitSplitting` give the splitting
  $t\mapsto(\varepsilon(t),t-\varepsilon(t)1)$ of
  $\mathrm{Sym}(M)$ as $\mathbb C\times\ker\varepsilon$, where $\varepsilon$ is the constant
  term.
- `unitBasis M` and `isUnitNormalized_unitBasis`: the basis of $\mathrm{Sym}(M)$ with index
  `Sum.inl ()` the tensor $1$ and all other vectors in $\ker\varepsilon$
  (`IsUnitNormalized`).

## Dependencies

All in the same directory:

- `ArthurOperatorTorus.lean`.
- `HarishChandraMapProof.lean`: `harishChandraMap_isomorphism`.
- `HarishChandraPolyPreimage.lean`: `exists_polyFamily_preimage`.
- `HarishChandraExpansionFamily.lean`: `transportFamily`,
  `eq_repr_of_isHarishChandraExpansion`.
- `HarishChandraLimitInvariance.lean`: `envelopingMap_eq_self_of_commute`.
- `ArthurCasimirProjection.lean`: `arthurConstantLinear`.

Also `Langlands/Algebra/PolynomialFamilies.lean`.
