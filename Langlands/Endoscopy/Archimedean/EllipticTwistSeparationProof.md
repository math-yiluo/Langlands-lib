# Recovering twists and phases

`Langlands.Endoscopy.Archimedean.ellipticTwistSeparation` proves `EllipticTwistSeparationStatement` of `EllipticParameter`. This gives the uniqueness assertion for normalized twists in Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, IV.1.2, p. 429, at the level of conjugacy, with the circle action of Waldspurger, *La formule des traces locale tordue*, §6.2.

## Proof

**Exponentials on the split coordinates.** Suppose that two exponentials agree on the heights of the fixed split subgroup. For any coordinate $i$ and any real $r$, the height takes the value $r e_i$ on `fixedSplit` by `SplitCoordinates`. Thus $\exp(z_i r)=\exp(t_i r)$ for every real $r$. Their real derivatives at zero are $z_i$ and $t_i$. Uniqueness of the derivative proves `Height.SplitCoordinates.character_inj`, even for complex parameters.

**Nonzero spaces.** The representation of an elliptic lift is an irreducible discrete series representation of the Levi, so its space is nontrivial (`NormalizerLift.IsElliptic.nontrivial`).

**Recovering the twist.** Let $U$ intertwine the twisted inducing representations in a conjugacy between $p_z$ and $q_t$, where $p$ and $q$ act trivially on the fixed split subgroup. Every element $a$ of the fixed split subgroup is central, so the conjugating element takes it to itself. Before twisting it acts trivially on both sides. Consequently
\[
  e^{\langle z,H(a)\rangle}Ux=e^{\langle t,H(a)\rangle}Ux .
\]
Taking $x\ne0$ and cancelling the nonzero vector $Ux$ proves equality of the exponentials at $H(a)$. The first step gives $z=t$ (`NormalizerLift.TrivialOnSplit.twist_eq`). The conjugacy equivalence for modification by a multiplier of absolute value one, `NormalizerLift.modify_conjugate_iff` in `LiftTwistProof`, then removes the common twist in both directions. This proves
\[
  p_z\sim q_t\quad\Longleftrightarrow\quad z=t\ \text{ and }\ p\sim q
\]
(`NormalizerLift.TrivialOnSplit.twist_conjugate_iff`), whenever the height gives split coordinates, $p$ and $q$ act trivially on the fixed split subgroup and the space of $p$ is nonzero.

**Phases.** Multiplication by a phase changes only the intertwining operator and leaves the inducing representation unchanged. The previous equivalence therefore applies to $ap$ and $bq$, which gives the first assertion. For $q=p$ it reduces the second assertion to the equivalence of $ap\sim bp$ with $a=b$. Since $p$ is essential, `NormalizerLift.Essential.eq_phase` from `LiftConjugacyProof`, applied with the reflexive conjugacy of $p$, forces $a=b$. Conversely identical phase multiples are conjugate by reflexivity.
