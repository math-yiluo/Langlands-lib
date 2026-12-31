# Conjugacy invariance through a simultaneous z-extension

`Weil.zConjugacy` proves [Weil.ZConjugacyStatement](WeilZConjugacy.md).
Fix a simultaneous z-extension `z` over a nonarchimedean local field $F$
of characteristic zero, a separable closure $K$, an absolute value and a
matched reference pair $(h',g')$. Suppose that the first pair changes by
$$
 h_1=aha^{-1},\qquad g_1=b_0gb_0^{-1},\qquad
 a\in H_1(K),\quad b_0\in G'(F),
$$
where both $h$ and $h_1$ belong to $H_1(F)$. Then any two
[witnessed relative values](WeilZExtension.md) for these first pairs and
the fixed reference agree. The witnesses may use different auxiliary
choices, including different cochains for the same twist.

This applies the matching rule of R. P. Langlands and D. Shelstad,
*On the definition of transfer factors* (1987), §4.4, p. 33, to the
relative factor of §3.7, p. 28, and uses the relative form of Lemma 4.1.C,
pp. 29–30. Geometric conjugacy on the endoscopic side reflects the
strongly regular correspondence of §1.3, pp. 6–7. Pages refer to the PDF
`langlands-shelstad-1987-definition-transfer-factors` (SHA-256
`ddfa14d0ec1b2acb75b1d27b96f50da9436351c9141937f6106774d9db38bea1`).

## Transporting a matching lift

By [zExtensionPointSurjectivity](../../GroupScheme/Torus/ZExtensionPointSurjectivityProof.md)
choose $b\in G'_1(F)$ above $b_0$. Given the first value witness and a
matching lift $x$ of $g$, `ZTransferData.conjugate_lift` proves that
$bx b^{-1}$ matches $h_1$ and projects to $g_1$. The projection follows
from the homomorphism law. For the image relation we transport the two
sides of an admissible embedding as follows.

* [at_lifts](WeilZRelativeProof.md) realizes the first value at $x$. The
  relative $\Delta_{III_1}$ witness gives an element of the simply
  connected cover whose projection $C$ conjugates $\psi_1(x)$ to the
  chosen quasi-split image. By [regular_lift](WeilZRegular.md), $x$ is
  strongly regular. `centralizerLeTorus_of_inner` and
  `isStronglyRegularPoint_imageInG` give strong regularity of the image.
  Hence `endoscopicCentralizerLeTorus` places the centralizer of $h$ in
  the chosen endoscopic torus $i(T_H(K))$.
* For each $\sigma\in\operatorname{Gal}(K/F)$ the elements $a$ and
  $\sigma(a)$ both conjugate $h$ to $h_1$. Thus $a^{-1}\sigma(a)$
  centralizes $h$ and belongs to $i(T_H(K))$. The helper `move_torus`
  applies [exists_isMaximalTorus_conj](StronglyRegularConjugate.md) to
  descend $\operatorname{Int}(a)\circ i_K$ to an inclusion $j$ over $F$.
  If $i(t)=h$, then $j(t)=h_1$ by injectivity of extension to $K$.
  This construction needs no torus chosen at $h_1$.
* [LocalConjugacy.move_conjugator](WeilLocalConjugacyProof.md) replaces
  the endoscopic conjugator $y_H$ by $ay_H$. The same map of abstract
  tori remains admissible. Put $B=\psi_1(b)$, suppressing extension to
  $K$. On the quasi-split side the new conjugator is $C B^{-1}$ because
  $$
  (C B^{-1})\psi_1(bxb^{-1})(C B^{-1})^{-1}
     = C\psi_1(x)C^{-1}.
  $$
  The image in the quasi-split torus therefore stays fixed.

## Comparing the values

If $(h,g)$ matches, take $x$ as above and a reference lift $x'$ from the
first witness. Apply `at_lifts` to the two witnesses at $(x,x')$ and
$(bxb^{-1},x')$. Both now use `z.inner₁.choose` as cochain. Strong
regularity of $x,x'$ and the conjugators $a,b$ give the hypotheses of
[innerFormRelativeFactorConjugacyCharZero](WeilInnerConjugacyProof.md)
for the lifted datum, which proves the equality.

If $(h,g)$ has no matching lift, a match for $(h_1,g_1)$ would let us
apply `conjugate_lift` to the **second** value witness with $a^{-1},b^{-1}$.
This would produce a match for $(h,g)$. Thus neither pair matches, and
`zero_of_no_match` gives zero for each value. The argument uses absence
of a matching lift, independently of any nonvanishing claim for the
factor at matching pairs.
