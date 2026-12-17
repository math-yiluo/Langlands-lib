# Changing the principal L-embedding in the absolute Artin factor

`Langlands.Endoscopy.Principal.GeometricVariationStatement` states the
geometric comparison of Atobe, Gan, Ichino, Kaletha, Mínguez and Shin
(AGIKMS), arXiv:2410.13504v3, Appendix E.5, pp. 201–202, as a conditional
reduction. This module proves conversion lemmas and states the general
comparison.

Write \(\widetilde\delta=\delta\rtimes\theta\), \(D=G/G_{\rm der}\),
\(q:G(F)\to D(F)\). For a related regular pair and the same auxiliary
choices, the target gives the changed cocycle \(\eta'=\alpha\eta\), its
`IsEta` conditions and
\[
  \Delta_{III}[\xi']=\chi_D(q\delta)^{-1}\Delta_{III}[\xi].
\]
For the corrected Whittaker normalization it gives, also on nonmatching
pairs,
\[
  \Delta_A[\xi'](\gamma,\widetilde\delta)
     =\chi_D(q\delta)\,\Delta_A[\xi](\gamma,\widetilde\delta).
\]
The statement also gives continuity and \(\theta\)-invariance of
\(\chi=\chi_D\circ q\). The multiplier uses the extension taking value
one on the pinned twist.

## Inputs for the calculation

The intended application is principal twisted endoscopy over a local
field \(F\) of characteristic zero, archimedean or nonarchimedean,
with simply connected derived group and \(\widehat D=Z(\widehat G)\).
Lean uses point groups and actions. The construction of the groups,
the identification of the dual tori, regularity and matching, and the
realization of absolute factors by these data enter in applying the
statement. In particular the theorem has no field or root datum argument
from which it could construct those identifications.

* `GeometricQuotient` supplies the quotient and base change data with
  \(q\theta=\theta_D q\). Continuity of \(q\) is an input.
  `IsRatio` uses the continuous central cocycle from
  `ratio_of_embeddings`, with its central coboundary for the action of
  the dual twist. Invariance of the resulting character is supplied by
  torus reciprocity in the application. There is no assumption that the
  values of \(\alpha\) are fixed.
* A value `X` of `RelatedFactors` supplies one presentation of the
  matched pair. Its `R` is the point data of `RelatedTori` for the
  admissible tori and \(S\simeq T_\theta\). Its `B` is the
  `TorusDiagram` with left edge induced by the dual of the inverse
  isomorphism and horizontal edges from a common choice of χ-data.
  Choosing these dual identifications and χ-data is external. The
  calculation needs the same arrows for both squares, `IsEta` for
  the first and commutation for the second. It applies more generally
  to any such arrows and point groups with the stated pairing laws.
* `X.P` pairs the two complexes of `R` and `B` on cycles modulo
  boundaries. `X.third` evaluates it on
  \((z_\sigma^{-1},\delta^*)\) and \((\eta^{-1},1)\).
  The projection \(p\) and dual inclusion \(i\) are `R.project` and
  `B.includeCenter`. The separate functoriality hypothesis `X.natural`
  says \(P(x,i_*y)=P_0(p_*x,y)\) for **all** cycles in the respective
  domains. It does not specify the change of the third factor.
* `X.fixed` records the four common nonzero terms with the Whittaker
  data fixed. `first` and `second` use the same `FixedFactors.artin`
  function. `factorOrZero` at `some X` coerces the corresponding unit
  to a complex number. At `none` both factors are zero, so a nonmatching
  pair requires no torus witness. The same case on both sides expresses
  the independence of matching from this change of embedding.

## Reciprocity and the two inversions

Use the pairing conventions of Kottwitz–Shelstad, *Foundations of
twisted endoscopy*, Appendix A.3, (A.3.12–13), pp. 137–138, with
the correction in arXiv:1201.5658v1, §§4.2–4.3, pp. 10–11. In
particular the corrected (A.3.13) evaluates the torus term as the
**inverse** of the Deligne pairing, hence the classical Artin pairing.
In the order of arguments used here, `CorrectedTorusPairing` reads
\[
 P_0((1,\mathrm{base}_D(d)),(a,1))
       =\mathrm{deligne}(a)(d)^{-1}
 \qquad(d\in D(F),\ a\in Z^1(W_F,Z(\widehat G))).
\]
`deligne` is a supplied family of characters, used only on continuous
cocycles. `IsArtinCharacter` requires \(\chi_D\) continuous,
\(\theta_D\)-invariant and equal to \(\mathrm{deligne}(\alpha)^{-1}\).
These are local normalization inputs. They involve no identification of
packet classifications.

`inv_parameter_cycle` checks the cocycle condition after inversion.
`CorrectedTorusPairing.inverse_value` uses the rational point cycle and
multiplicativity in the second argument. Cancellation gives value one
on the identity, and pairing the product of the inverse cocycle and the
cocycle gives
\[
 P_0((1,\mathrm{base}_D(d)),(\alpha^{-1},1))=\chi_D(d)^{-1}.
\]
This is the term that occurs because `TorusDiagram.representative_change`
inserts \(i_*(\alpha^{-1},1)\). By `RelatedTori.projected` the point
in the projected pairing is \(d=q\delta\). The conjugator in
\(G_{\rm sc}(\overline F)\) and its translate both map to one in \(D\).
`RelatedTori.descends` identifies the unique rational point. The
calculation for a general twisted conjugator has an extra term, as
illustrated in `GeometricProjectionGL` for the signed general linear twist.

Finally, Kottwitz–Shelstad, arXiv:1201.5658v1, §§5.4–5.5, pp. 14–15,
(5.4.1), (5.5.1–2), and AGIKMS, Appendix F, p. 212, give the sign
conventions. The same Artin \(\epsilon_L\) occurs in both corrected
Whittaker normalizations, with the original Tate–Nakayama and Langlands
pairing conventions for the pieces. For the identification with
(5.5.2) at the trivial twist see also Kaletha, arXiv:2210.02519v2,
pp. 26–27, (4.9.2). The Artin expression implemented here is
\[
 \epsilon_L(\Delta_I^{\rm new}\Delta_{III})^{-1}\Delta_{II}\Delta_{IV}.
\]
`FixedFactors.artin_change` substitutes \(c^{-1}x\) for \(x\) in
the third factor, commutes the units and obtains multiplication by
\(c\) after coercion to \(\mathbb C\). This second inversion accounts
for the multiplier in the absolute comparison.
