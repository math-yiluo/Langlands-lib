# Fixed points in one concave sign span

`FixedPointConcaveSignSpanStatement` works over \(K=F^{\mathrm{ur}}\) in the
setting of Kaletha–Prasad Proposition 12.8.5, with the same hypotheses as
`FixedPointRestrictionRayStatement`. A finite cyclic group \(\Theta\) whose
order is prime to the residue characteristic acts on \(H\), and
\(c:G\to H\) represents the fixed points. The group \(\Theta\) acts
compatibly on the reduced building of \(H\). The map of reduced buildings is
an equivariant fixed-point embedding, given on the lower apartment by an
affine map \(a\) followed by the action of \(h\in H(K)\). The map of split
tori \(q:S_G\to S_H\) forms the torus square: \(q\) followed by the upper
torus and conjugation by \(h\) agrees with the lower torus followed by
\(c\). The map \(q\) pulls every upper relative root \(b\) back to a lower
relative root \(q^*b\), and the centralizer \(Z_G(S_G)\) of the lower split
torus is a torus (`IsTorus BG.centralizer.Z`), as needed for the minimal
congruent filtration in the lower Moy–Prasad group. Let \(f\) be a concave function on the lower characters with values
in `DepthIndex` and let \(x\) be a point of the lower apartment.

Let \(\nu\) be any cocharacter of the lower split torus and \(q\circ\nu\)
its image in the upper split torus. The statement concerns the upper
concave root span at \(a(x)\) for the pulled-back function
\(b\mapsto f(q^*b)\), over the upper roots positive for \(q\circ\nu\). Its
preimage under the map on \(K\)-points of \(c\) followed by conjugation by
\(h^{-1}\) lies in the lower Moy–Prasad group \(G(K)_{x,f}\).

## Proof

1. **Rays.** Enumerate the indivisible \(\nu\)-positive lower roots as
   \(\alpha_1,\dots,\alpha_n\). Since \(\langle q^*b,\nu\rangle =
   \langle b, q\circ\nu\rangle\) (`characterLattice.pairing_precompose`),
   an upper root \(b\) is positive for \(q\circ\nu\) exactly when \(q^*b\)
   is \(\nu\)-positive. By root restriction and
   `exists_indivisiblePositiveRoot_ray`, \(q^*b\) then lies on the positive
   integral ray of some \(\alpha_r\). Let \(\Psi_r\) be the set of upper
   \(q\circ\nu\)-positive roots whose restriction lies on the ray of
   \(\alpha_r\). These sets cover the upper positive roots.
2. **Collection.** Concavity pulls back along \(q\)
   (`KPApartmentData.IsDepthConcave.pullback`), so
   `range_orderedConcaveRootSpans_eq` writes the image \(M(g)\) of a point
   \(g\) of the preimage as an ordered product \(v_1\cdots v_n\), with
   \(v_r\) in the span over \(\Psi_r\).
3. **Root groups.** By `concaveRootSpan_restrictionRay_eq_sup`, the span over
   the ray of \(\alpha_r\) is the join of the weighted terms on \(\alpha_r\)
   and \(2\alpha_r\). Both lie in the rational points of the relative root
   subgroup \(U_Q(\alpha_r)\) for the lower torus acting through
   \(Q=i_H\circ q\), the doubled term by `double_subgroup_le`.
4. **Fixed factors.** By the torus square, \(Q\) is the lower torus
   followed by \(j = \mathrm{Int}(h^{-1})\circ c\), and the action of
   \(\Theta\) conjugated by \(h\) fixes \(Q\). So each element of
   \(\Theta\) maps every \(U_Q(\alpha_r)\) into itself
   (`comp_mem_subgroup_of_fixes_torus`). It fixes \(M(g)\), which lies in the
   image of the fixed-point representation. Ordered multiplication on the
   groups \(U_Q(\alpha_r)\) is injective
   (`orderedRestrictedRootRayProduct_injective`), so each element of
   \(\Theta\) fixes every factor \(v_r\).
5. **Lifting.** The fixed-point representation lifts each \(v_r\) to a
   point \(v'_r\) of \(G(K)\). The single-ray comparison
   `fixedPointRestrictionRay` puts \(v'_r\) in \(G(K)_{x,f}\). Since \(j\)
   is a monomorphism, \(v'_1\cdots v'_n = g\), so \(g\in G(K)_{x,f}\).

## Source

This is the grouping of a sign factor by restriction rays in the proof of
Kaletha and Prasad, *Bruhat–Tits Theory: A New Approach* (2023),
Proposition 12.8.5, printed pp. 462–463 (PDF pp. 493–494). The collection
of filtered root groups in an arbitrary order is Proposition 7.3.12(3),
printed p. 250 (PDF p. 281). Extended depths follow corrected §1.6 of the
authors' *Corrections and additions* of 1 November 2024 (PDF pp. 21–22).
