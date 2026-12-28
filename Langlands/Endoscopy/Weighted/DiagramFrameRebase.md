# Intersected hyperspecial models at surviving twists

Waldspurger, *À propos du lemme fondamental pondéré tordu*, §5.4, p. 153, chooses each surviving torsion point in the Levi unit and corrects the conjugating element on the right in the connected centralizer. `HyperspecialTwistData.Rebase` allows any surviving point to serve as the integral base of the comparison.

`exists_rebase` uses the transported automorphism and its connected fixed group. The integral origin stays fixed. For the new base \(y\eta y^{-1}\), the neutral group and the twisting subgroup are the conjugates by \(y\) of the original groups. `relative` checks the Galois equation for \(zy^{-1}\) by expressing its cocycle as the conjugate by \(y\) of the product of the inverse cocycle of \(y\) and the cocycle of \(z\). `point` verifies that this relative transporter gives \(z\eta z^{-1}\).

When both transported points are integral, `compare` applies the integral twist comparison to the new base and the relative transporter. The resulting `DiagramIntegralTwist` includes the right correction in the neutral group, an integral conjugating automorphism, the isomorphism of the intersected models and the equalities on integral and unramified points. `target_range` identifies the geometric points of the target with the original neutral group conjugated by \(z\). This follows by comparing the actions at the same point and using density to identify the automorphisms.

`Family.comparisons` applies the construction to all surviving indices of the matching family using the chosen integral representatives. It requires no Lie vector at either index and no integrality of the initial base.
