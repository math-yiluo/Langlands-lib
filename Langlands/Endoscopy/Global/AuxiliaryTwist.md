# The automorphic character of a comparison

In Arthur, *A stable trace formula I*, §4, p. 58, the kernel
parameter gives the character used in the target central character.
In the auxiliary comparison of §6, pp. 82–83, an adjusted L-embedding
and the character associated with its difference from the standard
embedding enter the comparison of functions. This module gives the
character calculation for the conventions of
[AuxiliaryCocycle](AuxiliaryCocycle.md). The cocenter presentation below
is a way to implement the central parameter using the global
correspondence for tori. Its existence is a separate input.

## From the ratio to a character

Let \(p:C\to A\) be a comparison of attached data, with \(C\) finer.
Write \(c(w)\) for the central matrix in
\(\xi_C(x)=(c(w),1)j(\xi_A(x))\). In
`Realization.QuasiSplitAuxiliary.Attached.Hom`, a `Cocenter` consists of
the following data.

* \(q:C\to T\) is an fppf quotient by the derived subgroup, with
  \(T\) a torus. All these maps concern the designated group.
* For a maximal torus \(D_C\) of \(C\) with the dual model's embedding
  \(\hat\imath\), a continuous torus cocycle \(a:W_F\to\widehat T\)
  satisfies
  \[
    c(w)=\hat\imath\left(a(w)\circ X_*(q|_{D_C})\right).
  \]

This is motivated by the identification of the dual of the cocenter
with the dual center for a group with simply connected derived group.
The geometric quotient alone does not supply this formula.
`CocenterStatement` asks for these witnesses for every `Attached.Hom`
over a number field. It is unproved here. The statement uses the actual
matrix ratio and torus embedding, independently of any normalization of
the pairing.

For a presentation `L`, `L.character` is the continuous character
\[
    \chi(y)=\mathrm{pair}_T(a)(q(y)),\qquad y\in C(\mathbb A_F).
\]
`automorphic` follows from naturality of the rational diagonal and
automorphy in the normalized pairing. For a central torus \(i:V\to C\)
with dual projection \(I\), `projection` factors \(i\) through \(D_C\)
using `relativeMaximalTorusCentralFactor_comp`. Evaluating `I.torus` on
the matrix formula and composing the two cocharacter maps gives
\[
   I(c(w),1)=a(w)\circ X_*(q\circ i).
\]
By naturality between the two tori, `restrict_character` identifies the
pairing of this projection with \(\chi\circ i\). In particular `kernel`
and `Hom.character_eq` give
\(\lambda_C(z)=\chi(i_C(z))\lambda_A(k(z))\) for the kernel map \(k\).

## Extended center and test functions

Write \(X,Y\) for the inverse images of \(Z\) in \(C,A\).
`CentralMap` includes a map \(d:X\to Y\) over \(Z\) compatible with
\(p\) on the embeddings and with \(j\) on the dual projections.
Both canonical extensions use the same projection to \(\widehat Z\)
on the original side. `extension_cocycle` divides the two projection
cocycles defining an extension parameter, checks continuity on each
cocharacter and descends along the splitting of the endoscopic group.

`CentralMap.parameter` substitutes the adjusted embedding in the
defining equation for the extension parameter. The two contributions
from \(\widehat Z\) agree by composition of cocharacter maps. Uniqueness
gives the product of the projected ratio and the pullback of the old
parameter. `extended` applies multiplicativity and naturality of the
torus pairing. For the target characters obtained by multiplying each
canonical extension by the pullback of the same \(\zeta\), `target`
therefore gives
\[
 \widetilde\zeta_C(z)=\chi(i_X(z))\widetilde\zeta_A(d(z)).
\]
Here \(i_X\) denotes the inclusion of \(X\) in \(C\). The hypotheses
explicitly identify the stored extensions as canonical for these
projections.

With this **direct** parameter convention, `pull` is
\[
   f\longmapsto \left[y\mapsto\chi(y)^{-1} f(p(y))\right].
\]
The inverse is determined by the action on tests. In `pull_central`,
substitution of \(i_X(z)y\) gives the two factors
\(\chi(i_X(z))^{-1}\) and \(\widetilde\zeta_A(d(z))^{-1}\), hence the
required multiplier \(\widetilde\zeta_C(z)^{-1}\). This assertion is on
functions on adelic points. Local test space membership, integral
conditions and matching of orbital integrals require further input.

For the first arrow of `FibreComparison`, the ratio is \(1\).
`trivial` chooses the constant cocycle \(1\) on the same quotient.
`trivial_character` proves its character is trivial by multiplicativity
and cancellation. The other arrow uses the ratio computed in
`FibreComparison.ratio_right`.

For successive arrows \(C\to A\to B\), `Composite` assumes a third
arrow with the composite geometric and standard L-maps. It records
maps from its cocenter quotient to the two earlier quotients, compatible
with the maps from \(C\), and requires its torus parameter to be the
product of the two pulled back parameters. This is the torus version of
the factor in `adjusted_comp_apply`. `Composite.character` derives
\(\chi_{13}=\chi_{12}(\chi_{23}\circ p)\) by multiplicativity and
naturality. Substitution proves `Composite.pull`. The construction of
compatible presentations for a triple is outside these results.
