# Fourier inversion for a block of standard modules

Arthur, *The endoscopic classification of representations*, §3.5,
pp. 153–156, (3.5.2)–(3.5.6), uses a finite central cover
$1\to Z\to E\to R(\sigma)\to 1$. The normalized intertwining
operators act on $Z$ by $\chi^{-1}$. The labels $a$ for the standard
modules have central character $\chi$.

`InducingBlock` takes the induced action with identity lift and the
actions on the standard modules as `TestAction`s. It assumes a
`RGroup.Resolution` by the standard modules with the dual multiplicity
spaces and requires the integrated action to respect the inclusions.
The representative `pick r` agrees with $r$ up to conjugacy and a
central factor and is the identity on the central subgroup. This
choice need not distinguish elements of the same class.

`StandardFourierStatement` assumes `RGroup.TraceStatement` and gives
both character identities. Write $V_r(f)$ for `LiftedTrace.atLift`,
the trace in (3.5.3), and $S_a(f)$ for `InducingBlock.standard`.
Then
\[
 V_r(f)=\sum_a \operatorname{tr} a(r^{-1}) S_a(f),\qquad
 S_a(f)=\sum_{r\in E_{\rm ess}} |E|^{-1}\operatorname{tr}a(\mathrm{pick}(r))
 V_{\mathrm{pick}(r)}(f).
\]
Here an essential lift is one for which every central translate
conjugate to it has translating element in $\ker\chi$. The chosen
representative of an essential lift is essential. The sum counts all
such lifts with repetitions of the chosen representatives. In Arthur's
(3.5.4) one sums over the quotient with factor $|R(\sigma)|^{-1}$.
The summand before division by the order is unchanged by central
translation, so summing over the full cover multiplies both the sum
and the denominator by $|Z|$. The omitted terms vanish. For a lift
represented by the identity the coefficient is positive, and the
specified `first` lift has that representative. No abelian hypothesis
on the cover is needed.
