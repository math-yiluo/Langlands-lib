# Proof of the two rational tori of an unramified diagram

`Langlands.Endoscopy.Weighted.diagramUnramifiedTori` proves
[`DiagramUnramifiedToriStatement`](DiagramUnramifiedTori.md). The construction in
`DiagramUnramifiedToriProof.diagramUnramifiedTori_of` combines five results.

- [`diagramEpsilonTorus`](DiagramEpsilonTorusProof.md) gives the torus through \(\epsilon\).
- [`diagramIntegralTransport`](DiagramIntegralTransportProof.md) supplies an integral conjugator.
- [`diagramWeylCorrection`](DiagramWeylCorrectionProof.md) matches the Frobenius actions.
- [`diagramConjugateTorus`](DiagramConjugateTorusProof.md) constructs the second rational torus.
- [`diagramQuotientDescent`](DiagramQuotientDescentProof.md) descends the quotient morphism.

The construction corresponds to the proof of Waldspurger, *L’endoscopie tordue n’est pas si
tordue, intégrales orbitales*, manuscript of 15 May 2006, §5.9(ii), pp. 69–70, through
equation (2). In the notation below, \(B=T^\flat\) and \(S=T_0\). The proof first
chooses \(B\) through \(\epsilon\) and then finds a transporter from \(B\) to \(U\).
Write \(K=F^{\rm sep}\), \(\sigma\) for the chosen
Frobenius `diagramFrobenius F`, \(I\) for the inertia subgroup `separableInertia F`, and
\(F^{\rm nr}\) for its fixed field `inertiaFixedField F`. Fix a diagram `D`, and a point
\(\epsilon\) of \(H(K)\) satisfying the hypotheses of the statement. Local lemmas sit in the
namespace `Langlands.Endoscopy.Weighted.DiagramUnramifiedToriProof`. We use ordinary
function composition, so the Lean composite `f ≫ g` is \(g\circ f\).

## The steps of `diagramUnramifiedTori_of`

1. **The torus through \(\epsilon\).** `DiagramEpsilonTorusStatement`, applied to `D.redH`,
   `D.N`, `D.redN` and \(\epsilon\), gives the automorphism `adj` with its integral extension
   and torsion, the neutral fixed group \(k:E\to H\) with its model `ME`, the maximally split
   maximal torus \(b:B\to E\) with the model `MB`, and the point `e` of \(B\) with image
   \(\epsilon\). These fill the first block of fields of `DiagramIntegralPair` unchanged.

2. **The cover and the conjugator \(h\).** `DiagramIntegralTransportStatement`, applied to the
   simply connected derived cover `D.coverH` and `D.N`, gives the model `MH` of
   \(H_{\rm SC}\) with the fields `redMH`, `integralH`, `rationalH` and `unramifiedH`. Its
   transport clause for the maximal tori \(k\circ b\) and \(u\) uses the reductivity
   and closed embeddings from `modelB` and `D.modelU`. It yields \(h\in\) `unramifiedUnit MH`
   such that conjugation by \(h'=j_{\rm sc}(h)\), where \(j_{\rm sc}\) is the map
   `D.Hsc.affinePointsTarget (D.l ≫ D.j)` on
   \(K\)-points, carries the \(K\)-points of \(B\) onto those of \(U\).

3. **The isomorphism `d`.** `exists_conjugatesTori` turns this equality of point groups into
   an isomorphism \(d:B_K\cong U_K\) with `GeometricLie.ConjugatesTori K (b ≫ k) D.u h' d`.
   Maximal tori are smooth (`GroupScheme.IsTorus.smooth`), so after base change to \(K\) the
   embedding of \(B\) composed with the inner automorphism at \(h'\) and the embedding of \(U\)
   are smooth closed subgroups with the same \(K\)-points. Over an algebraically closed field,
   such subgroups represent the same subgroup functor
   (`SubgroupFunctor.IsRepresentedBy.eq_iff_algClosed_points_of_smooth` in
   [`SmoothSubgroupPointComparison`](../../GroupScheme/Absolute/SmoothSubgroupPointComparison.md)),
   which gives the unique isomorphism
   `existsUnique_iso_of_range_eq`. The lemma `conjugate_range` adapts the argument in
   [`DiagramTorusConjugacyProof`](DiagramTorusConjugacyProof.md) to an arbitrary universe.
   It compares images before and after base change via `mem_range_baseChange`, a
   rational-point formulation of `DiagramConjugateTorus.mem_range_baseChange_iff`.
   The identity `DiagramQuotientDescentProof.baseChangeCoeffEquiv_symm_eq_sectionOver`
   identifies the resulting section with the one used in `ConjugatesTori`.

4. **The Frobenius twist of \(h'\) normalizes \(U\).** Galois conjugation of coefficients
   commutes with every \(F\)-homomorphism of group schemes
   (`DiagramQuotientDescentProof.affinePointsTarget_smul`). Hence it preserves the image of
   each such map on \(K\)-points
   (`map_smul_range`). The group lemma `map_conj_smul_mul_inv` then shows the following. If
   \(y\) conjugates a subgroup \(V\) onto \(W\) and an automorphism \(\sigma\) preserves both,
   then \(\sigma(y)y^{-1}\) normalizes \(W\). Indeed,
   \(\sigma(y)y^{-1}\,W\,y\sigma(y)^{-1}=\sigma(y)V\sigma(y)^{-1}=\sigma(yVy^{-1})=\sigma(W)=W\).
   With \(V=B(K)\), \(W=U(K)\) and \(y=h'\) this is the hypothesis of the Weyl correction.

5. **The point \(g_0\).** `DiagramWeylCorrectionStatement`, applied to the cover \(C\), its
   model `D.L`, the torus `D.r` with model `D.P`, the map
   \(v=\mathrm{incl}\circ i\circ p:C\to G\), the tori `D.t` and `D.u`, the point map
   `diagramExtensionPoints D.ξ`, the comparison `D.weyl` and \(h'\), gives
   \(a\in\) `unramifiedUnit D.L`. Write \(g=v(a)\) and \(n=g\sigma(g)^{-1}\). The correction
   gives that \(n\) normalizes \(T(K)\), together with the Frobenius implication relating
   \(n\) and \(\sigma(h')h'^{-1}\). Connected reductivity of \(C\) comes from
   `D.cover.isSimplyConnectedCover` via semisimplicity. The field `g₀` is \(a\)
   and `unitC` is the membership of \(a\).

6. **`unitG`.** A homomorphism of integral models carries unramified integral points to
   unramified integral points (`affinePointsTarget_mem_unramifiedUnit`). This is the forward
   half of `unramifiedUnit_eq_comap` in
   [`GeometricFixedCosetProof`](GeometricFixedCosetProof.md), which needs no closedness.
   Applied to the model homomorphism in `D.integral`, it gives \(g\in\) `unramifiedUnit D.M`.

7. **\(\theta\) fixes \(g\).** The neutral fixed group satisfies
   \(\theta\circ\mathrm{incl}=\mathrm{incl}\) (`IsConnectedFixed.comp_eq`). Hence
   \(\theta\circ v=v\), and \(\theta(g)=g\) by `DiagramQuotientDescentProof.affinePointsTarget_comp`.

8. **The torus `S`.** `DiagramConjugateTorusStatement`, applied to \(G\), `D.M`, the torus
   `D.t` with model `D.Q`, the point \(g\) and the normalization from step 5, gives the
   maximal torus \(s:S\to G\) with intersected model `MS`, split over \(F^{\rm nr}\), and
   \(c:S_K\cong T_K\) with `ConjugatesTori K s D.t g c`. Its last clause, applied to
   \(\theta\), \(\alpha\), `D.restrict` and step 7, gives \(\beta\) with
   \(\theta\circ s=s\circ\beta\).

9. **Inertia.** Inertia fixes every point coming from \(F^{\rm nr}\)
   (`inertia_smul_affinePointMap`, by `mem_inertiaFixedField_iff`). It therefore fixes every
   point of an `unramifiedUnit`, which is by definition such an image
   (`inertia_smul_eq_of_mem_unramifiedUnit`). Since inertia commutes with \(v\) and \(j_{\rm sc}\), it
   fixes \(g=v(a)\) and \(h'=j_{\rm sc}(h)\). Its compatibility with `diagramExtensionPoints D.ξ` is
   `D.inertia`.

10. **The quotient \(\pi\).** `DiagramQuotientDescentStatement`, applied to \(s\), \(t\),
    \(k\circ b\), \(u\), the points \(g\) and \(h'\), the isomorphisms \(c\) and \(d\), the
    automorphisms \(\theta,\alpha,\beta\) with their restriction equations, `D.ξ` with
    `D.quotient`, step 9 and the Frobenius implication of step 5, gives
    \(\pi:S\to B\). The comparison `compare` is the equality
    \(\pi_K=d^{-1}\circ\xi\circ c\) of group scheme morphisms, as in (2).
    On \(K\)-points the map is surjective with kernel
    \(\{x\beta(x)^{-1}\mid x\in S(K)\}\).

The construction collects these data into a `DiagramIntegralPair`. The proof uses
`convert compare using 2` to identify the implicit objects in the comparison of step 10
with those in the structure field.
