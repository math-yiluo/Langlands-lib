# Proof of Levi equivariance and uniqueness for the completion comparison

`Langlands.Aubert.General.RepresentedParabolic.leviCompletionEquivariance`
proves the implication `LeviCompletionEquivarianceStatement`: from
`LeviCompletionOppositeJacquetStatement` it derives the unnormalized,
Levi-equivariant, natural and uniquely characterized comparison
\(\bar V^{N(F)} \simeq \overline{V_{\bar N}}\). The source is Renard,
*Représentations des groupes réductifs p-adiques*, French edition of
9 July 2026, VI.9.7 and the Hom calculation after its proof, printed
pp. 205–206 / PDF pp. 211–212. That calculation uses the isomorphism
\(\bar V^N \simeq \overline{V_{\bar N}}\) as an isomorphism of
\(M\)-modules for the unnormalized action on the coinvariants; the target
here is the completion for `leviUnnormalizedJacquetFunctor`.

## A cofinal family of Levi indices

Write \(N_G\), \(\bar N_G\) and \(M_G\) for the images in \(G(F)\) of the
rational points of the two radicals and of the common Levi.

* `DynamicLeviConjugacy.exists_cocharacter_parabolic_levi` gives a
  cocharacter \(\chi\) with \(\bar P = P(\chi)\) and \(M = Z(\chi)\). By
  `pointImage_radical_eq_dynamic` and `pointImage_opposite_radical_eq_dynamic`
  (the latter using \(P(F) \cap \bar P(F) = M(F)\)), \(\bar N_G\), \(M_G\) and
  \(N_G\) are the rational points of \(U(\chi)\), \(Z(\chi)\) and
  \(U(\chi^{-1})\).
* `RationalPointFamily.dynamic_exists_central_hasOppositeIwahoriContractionBasis`
  then supplies an element \(g\) central in \(M_G\) together with a
  neighbourhood basis of compact open subgroups \(K\) satisfying the Iwahori
  contraction conditions `Jacquet.IsIwahoriContraction K NbarG MG NG g`.
* For each compact open \(K\) of \(G(F)\), the index \(J(K)\) is
  `Jacquet.leviCompactIndex` (the intersection \(K \cap M_G\), using that
  \(M_G\) is closed by `isClosed_leviPoints`) pulled back along
  `leviPointsEquiv`; its points are exactly the \(z \in M(F)\) with
  \(z \in K\). By `Jacquet.oppositeCompressionIndices_levi_cofinal` every
  compact open subgroup \(A\) of \(M(F)\) contains some \(J(K)\) with \(K\) a
  contraction index.

Since an element \(b\) of a completion satisfies
\(e_A\, b_{J} = b_A\) whenever \(J \le A\), two elements of
\(\overline{V_{\bar N}}\) whose components agree at every \(J(K)\), \(K\) a
contraction index, are equal (the local lemma `targetExt`).

## The comparison and its characterization

The assumed statement gives linear equivalences \(F_\pi\) into the completion
of the normalized Jacquet module, satisfying the component formula and
componentwise naturality. Composing with
`leviJacquetCompletionNormalizationEquiv`, which keeps every component
unchanged, gives \(\varphi_\pi\) into the unnormalized completion. The
component formula transfers after identifying \(M_G\), the image on rational
points of the composite `mbar ≫ pbar` (first \(\bar m\), then \(\bar p\)),
with `pointImage (m ≫ p)`, using the hypothesis `mbar ≫ pbar = m ≫ p`; in
ordinary composition notation this is \(\bar p \circ \bar m = p \circ m\).

*Uniqueness.* If \(\psi\) also satisfies the component formula, then
\(\psi_\pi(x)\) and \(\varphi_\pi(x)\) both have component
\(j_{\bar N}(x_K)\) at every \(J(K)\) with \(K\) a contraction index for the
fixed \(g\), so they are equal by the cofinality argument above.

*Levi equivariance.* Let \(z \in M(F)\) with image \(a \in M_G\). Since \(a\)
normalizes \(N_G\) (`pointImage_opposite_levi_le_normalizer`), the family
\(\pi(a)\,x_{a^{-1}Ka}\) is again \(N_G\)-fixed; this is the required
\(y\), whose underlying family is `translate π.representation a x.1.1`. For a
contraction index \(K\), the conjugate \(a^{-1}Ka\) is again a contraction
index for the same \(g\) (`Jacquet.IsIwahoriContraction.conj_of_normalizes`,
using that \(a^{-1}\) normalizes \(\bar N_G\), \(M_G\) and \(N_G\) and commutes
with \(g\)), and the conjugate \(z^{-1}J(K)z\) consists exactly of the
\(w \in M(F)\) whose image lies in \(a^{-1}Ka\). The
component formula at \(K\) for \(y\) and at \(a^{-1}Ka\) for \(x\) reduces
the equality of the \(J(K)\)-components of \(\varphi_\pi(y)\) and
\(z \cdot \varphi_\pi(x)\) to the fact that the Jacquet quotient map
`Jacquet.Localization.mk` intertwines \(\pi(a)\) with the unnormalized action
of \(z\); this holds by definition of the action on the coinvariants.
Cofinality then gives equality in the completion.

*Naturality.* For \(f : \pi \to \sigma\), the components of
`mapFixed … (SmoothRep.hom f) x` are the images under \(f\) of those of
\(x\) (`mapFixed_apply`), so the assumed naturality of \(F\), together with
the fact that normalization does not change the morphism on coinvariants or
the components, gives the componentwise equality expressed by
`CompactCompletion.map`.
