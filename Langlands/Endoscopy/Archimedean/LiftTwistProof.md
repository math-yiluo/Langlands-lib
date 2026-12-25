# Conjugacy and imaginary twists

The module `Langlands.Endoscopy.Archimedean.LiftTwistProof` proves `LiftTwistStatement` of `Langlands.Endoscopy.Archimedean.LiftTwist` as the theorem `Langlands.Endoscopy.Archimedean.liftTwist`. It uses the conventions of `NormalizerLift` for the actions of Waldspurger, *La formule des traces locale tordue*, arXiv:1205.1100v2, §2.8, p. 40. The specialization to imaginary twists concerns the action in Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, IV.1.2, pp. 428–429.

## Modification and conjugacy

Fix witnesses $(g,e,U,m)$ for conjugation, with $\delta g=mg\gamma$. The character $\chi$ of the multiplier is invariant under conjugation, by cancellation of $\chi(g)$ (`Multiplier.char_conj`). This cancels the scalar in the intertwining equation for the two subgroup representations. Applying the right transformation law of the torsor factor $c$ at $mg\gamma$ and $g^{-1}$, then the left law, and finally $\chi(g)\chi(g^{-1})=1$ gives (`Multiplier.factor_conj`)
\[
c(\delta)\omega(g^{-1})=\omega'(g^{-1})\chi(m)c(\gamma).
\]
Thus the modified equation for the two operators differs from the original equation by the common factor $c(\delta)$, which is nonzero. Both cancellations are reversible with the same witnesses. This gives `NormalizerLift.modify_conjugate_iff`.

Scalar multiplications commute, so modification commutes with the phase action (`NormalizerLift.modify_phase`). Applying the conjugacy equivalence to a lift and its phase multiple proves `NormalizerLift.modify_essential_iff`.

## Imaginary twists

For a height, distributivity in the finite pairing and the exponential addition formula identify the multiplier for a sum with the product of the two multipliers. Both for addition and for a zero twist, the conjugacy witnesses in `NormalizerLift.twist_laws` use identity elements and identity maps. The scalar equalities apply to the representation on the subgroup and to the operator at the torsor point separately.
