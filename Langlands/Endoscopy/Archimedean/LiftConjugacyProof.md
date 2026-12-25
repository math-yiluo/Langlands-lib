# Composition of conjugations and uniqueness of phase

The module `Langlands.Endoscopy.Archimedean.LiftConjugacyProof` proves `LiftConjugacyStatement` of `Langlands.Endoscopy.Archimedean.NormalizerLift` as the theorem `Langlands.Endoscopy.Archimedean.liftConjugacy`. The proof is a direct calculation with the formulas of Waldspurger, *La formule des traces locale tordue*, arXiv:1205.1100v2, §§2.8–2.9. The circle action is the one used for the elliptic indices in Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, IV.1.2 and IV.1.4.

For a witness $(g,e,U,m)$ of conjugacy the two identities on the point and operator are
\[
 \gamma' g=mg\gamma,\qquad A'U=\omega(g^{-1})\sigma'(m)UA.
\]
The character on the inverse is the right multiplier of §2.8, p. 40, as explained in `NormalizerLift`.

## Inner translates

In `NormalizerLift.inner_translate`, set $b=\operatorname{Ad}_\gamma a$. The point equation is then the defining property of $b$. The action of $(ba^{-1})a$ is the action of $b$, so intertwining and $\omega(a^{-1})\omega(a)=1$ give the operator equation.

## Equivalence

The identity elements and identity maps give reflexivity (`NormalizerLift.Conjugate.refl`). Following the witness by $(g',e',U',m')$ gives the composite $(g'g,e'\circ e,U'\circ U,m'e'(m))$ (`NormalizerLift.Conjugate.trans`). In the point equation one moves $m$ across $g'$ using $g'm=e'(m)g'$. In the operator equation one moves $\sigma'(m)$ across $U'$ by intertwining and combines the two character factors, $\omega((g'g)^{-1})=\omega(g^{-1})\omega(g'^{-1})$.

The inverse witness is $(g^{-1},e^{-1},U^{-1},e^{-1}(m^{-1}))$ (`NormalizerLift.Conjugate.symm`). To verify the inverse point equation the proof translates both sides on the right by $g$, an injective operation with inverse right translation by $g^{-1}$. For the operator equation it writes an arbitrary vector as $Ux$ and applies $U$ to both sides.

## Phases and essentiality

The same witness works when both operators are multiplied by a shared phase, by complex linearity (`NormalizerLift.Conjugate.phase`). The identity and product laws for phases (`NormalizerLift.phase_one`, `NormalizerLift.phase_mul`) give the converse by multiplication by the inverse phase (`NormalizerLift.phase_conjugate_iff`).

A conjugacy between a lift and one of its phase changes can now be transported along any conjugacy, so conjugation preserves essentiality (`NormalizerLift.Conjugate.essential`). Commutativity of the circle gives invariance under phase changes as well (`NormalizerLift.phase_essential_iff`): a conjugacy from $zA$ to $tzA$ is the phase change by $z$ of a conjugacy from $A$ to $tA$.

Finally, if conjugate lifts remain conjugate after multiplication by $z$ and $t$, composing with the reversed conjugacy scaled by $t$ and cancelling $z$ shows that the first lift is conjugate to its multiple by $tz^{-1}$. Essentiality forces $tz^{-1}=1$ (`NormalizerLift.Essential.eq_phase`).
