# The determinant of `ad Z` on a dynamic radical

The module `Langlands.Endoscopy.Weighted.RadicalDeterminant` (namespace
`Langlands.Endoscopy.Weighted.RadicalDeterminant`) computes the Jacobian
factor of the map \(n \mapsto \operatorname{Ad}(n^{-1})Z - Z\) on a unipotent
radical at field level. Let \(G\) be a connected reductive group over a
nonarchimedean local field \(F\) and \(\nu\) a cocharacter of \(G\). Let
\(l : L \to G\) represent the centralizer \(Z_G(\nu)\), and let
\(\mathfrak u = \operatorname{Lie} U_G(\nu)\) be the Lie algebra of the dynamic
unipotent subgroup, read as the range of `Lie.targetMapLinear
(Dynamic.Affine.unipotentHom ν) F`. Let \(z \in \operatorname{Lie}(L)(F)\) and
\(Z = l(z)\). Assume the centralizer of \(Z\) in \(G\) is represented by a
maximal torus. Then \(\operatorname{ad} Z\) restricted to \(\mathfrak u\) is
invertible, and

\[
\bigl|\det(\operatorname{ad} Z|_{\mathfrak u})\bigr|_F^{-1}
  \;=\; \frac{|D_L(z)|_F^{1/2}}{|D_G(Z)|_F^{1/2}}
\]

(`ofReal_inv_det_eq`). Here \(|D(\cdot)|^{1/2}\) is `lieDiscriminantFactor F`
and \(|\cdot|_F\) is `LocalField.residueNormalizedAbsoluteValue F`. Both sides
are read in `ENNReal.ofReal`. The same identity holds with \(Z\) replaced by
\(Z' = l(m \cdot z)\) for any \(m \in L(F)\), with the right side still that
of \(z\) (`ofReal_inv_det_smul_eq`).

This is the classical fact behind the descent of orbital integrals to a Levi
subgroup. For \(Z\) regular semisimple in the Levi algebra
\(\mathfrak m = \mathfrak g^{\nu}\), one has
\(\mathfrak g = \mathfrak m \oplus \mathfrak u \oplus \bar{\mathfrak u}\). The
discriminant factors as
\(D_G(Z) = D_M(Z)\,\det(\operatorname{ad} Z|_{\mathfrak u})\,
\det(\operatorname{ad} Z|_{\bar{\mathfrak u}})\), and the two radical
determinants agree up to sign. The module proves at field level, for an
arbitrary representative \(l\) of the centralizer, what the private lemmas
`base_factor` and `conjugate_factor` of
`Langlands.Endoscopy.Weighted.ParahoricRadicalProof` prove for the generic
Levi of an integral model. The proofs follow theirs.

## Statements

- `det_restrict_conj`: if a Lie algebra automorphism \(E\) maps a submodule
  \(\mathfrak n\) onto itself, then
  \(\det(\operatorname{ad} E(Z)|_{\mathfrak n}) = \det(\operatorname{ad}
  Z|_{\mathfrak n})\).
- `ad_mem_positiveWeights`, `ad_mem_negativeWeights`: a vector of weight zero
  for \(\nu\) preserves the sum of the positive (resp. negative) weight
  spaces of \(\nu\).
- `range_eq_weightSpace_zero ν l hl`: the image of
  \(\operatorname{Lie}(L)\) under \(l\) is the weight-zero space of \(\nu\).
- `map_conjugation_radical ν l hl m`: conjugation by \(l(m)\),
  \(m \in L(F)\), maps \(\mathfrak u\) onto itself.
- `ad_mem_radical ν l hl z`: \(\operatorname{ad} l(z)\) preserves
  \(\mathfrak u\).
- `ofReal_inv_det_eq hG ν l hl z ht`: for every proof `hn` that
  \(\operatorname{ad} Z\) preserves \(\mathfrak u\), the determinant of the
  restriction is nonzero and
  `ENNReal.ofReal (|det|_F)⁻¹ = ENNReal.ofReal (lieDiscriminantFactor F z /
  lieDiscriminantFactor F Z)`.
- `ofReal_inv_det_smul_eq hG ν l hl z ht m`: the same for
  \(Z' = l(m \cdot z)\), with the discriminant ratio of \(z\).

The hypothesis `ht` says the element centralizer
`Lie.elementCentralizer G Z.toMul` is represented by a maximal torus
\(j : T \to G\).

## Proof

*Weights.* `range_eq_weightSpace_zero` rewrites
\(\operatorname{range}(dl) = \operatorname{Lie} Z_G(\nu)\)
(`SubgroupFunctor.lie_eq_range`). The dynamic Lie algebra theorem
`dynamicLie` identifies the latter with the weight-zero space. For a
weight-zero vector \(Z\) and a vector \(y\) of weight
\(\pm(n+1)\), the bracket \([Z, y]\) has weight \(0 + (\pm(n+1))\)
(`Lie.lie_mem_weightSpace_add`). Induction over the supremum
(`Submodule.iSup_induction`) gives `ad_mem_positiveWeights` and
`ad_mem_negativeWeights`. With `LeviLatticeActual.range_unipotentHom`, which
identifies \(\mathfrak u\) with the positive weights, this gives
`ad_mem_radical`.

*Conjugation.* The point \(g = l(m)\) lies in \(Z_G(\nu)(F)\), the range of
\(l\). So it lies in the torus centralizer of \(\nu\)
(`torusCentralizer_gm_eq_dynamicCentralizer`) and normalizes \(\nu\) with
the identity automorphism. Its adjoint action is `basePointAdjoint g`, which
maps each weight space of \(\nu\) onto itself
(`IsNormalizingPoint.map_weightSpace`). Hence it maps the positive weights,
that is \(\mathfrak u\), onto itself. This is `map_conjugation_radical`.

*Determinant.* In `ofReal_inv_det_eq`, \(Z = dl(z)\) has weight zero.
`RadicalOpposition.centralizer_det` uses the maximal torus `ht` to show three
things: the kernel of \(\operatorname{ad} Z\) lies in the weight-zero space,
\(D_G(Z) \ne 0\), and
\(\det(\operatorname{ad} Z|_{\bar{\mathfrak u}}) = (-1)^{\dim \mathfrak u}
\det(\operatorname{ad} Z|_{\mathfrak u})\). The block factorization
`RadicalOpposition.factor` then applies to the injective Lie map
\(dl\) (`Lie.targetMapLinear_injective`, since \(l\) is a monomorphism) and
the complement
\(\mathfrak g = \mathfrak m \oplus (\mathfrak u \oplus \bar{\mathfrak u})\)
(`isCompl_zero_sup`, `disjoint_positive_negative`). It gives
\(D_G(Z) = D_L(z) \cdot (-1)^{\dim\mathfrak u} \cdot
\det(\operatorname{ad} Z|_{\mathfrak u})^2\) and
\(|D_G(Z)|^{1/2} = |D_L(z)|^{1/2}\,|\det(\operatorname{ad}
Z|_{\mathfrak u})|_F\). Since \(D_G(Z) \ne 0\), both \(D_L(z)\) and the
determinant are nonzero, and `ofReal_inv_eq_ratio` rearranges the second
identity.

*Conjugate.* In `ofReal_inv_det_smul_eq`, conjugation by \(l(m)\) maps
\(dl(z)\) to \(dl(m \cdot z)\) (`smul_targetMapLieHom`) and preserves
\(\mathfrak u\). So `det_restrict_conj` identifies the two determinants and
the claim reduces to `ofReal_inv_det_eq`.
