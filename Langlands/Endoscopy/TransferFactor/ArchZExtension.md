# Transfer via a simultaneous z-extension at infinite places

For an endoscopic extension without a chosen L-group presentation, use the
construction of Langlands and Shelstad, *On the definition of transfer
factors* (1987), §4.4, pp. 33–34. Fix the [simultaneous lift](WeilZExtension.md)
`Weil.ZTransferData` for the ordinary datum. In particular $G_1$ and $G'_1$
are z-extensions of the quasi-split group and its inner form, and $H_1$ is
the corresponding central extension of $H$. Only the lifted endoscopic
extension needs the pinned section used to compute $\Delta_{III_2}$.

`Weil.ZTransferData.IsArchRelativeFactorValue` applies §4.4 to the
[archimedean §3.7 formula](ArchFactors.md). Take $h,h'\in H_1(F)$ passing
the projected strong $G$-regularity test and strongly regular
$g,g'\in G'(F)$. Require a matching lift $x'\in G'_1(F)$ of $g'$ for
$h'$. The first pair then has two cases.

* For a matching lift $x$ of $g$ for $h$, the value is witnessed by
  `Arch.IsInnerFormRelativeFactorValue` on $(h,x;h',x')$ for some
  cochain realizing the lifted twist. This uses the sign evaluation twice
  in the ratio of the $\Delta_I$ terms and once in relative $\Delta_{III_1}$.
* If there is no matching lift for $(h,g)$ the value is zero.

The following statements in `Arch.Weil` take $F$ of characteristic zero
isomorphic to $\mathbb R$ or $\mathbb C$, $K$ a separable closure and an
absolute value, intended to be the real absolute value or complex modulus.
They compare given evaluations with fixed simultaneous lift data.

* `ZRelativeFactorStatement` asserts single-valuedness, including independence
  of the point lifts, and $r_{12}r_{23}=r_{13}$ for three evaluations
  (Theorem 3.7.A and Lemma 4.1.A applied through §4.4).
* `ZConjugacyStatement` asserts that with the reference pair fixed the value
  is unchanged by $H_1(K)$-conjugacy of the first $H_1(F)$ argument and
  $G'(F)$-conjugacy of the first group argument (Lemma 4.1.C and §4.4).

These statements do not assert existence of lifts or compare arbitrary
changes of the auxiliary extension.
