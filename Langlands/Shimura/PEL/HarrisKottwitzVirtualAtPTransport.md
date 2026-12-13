# Local transport at the prime of reduction

In the change of polarization at the end of Kottwitz, *Points on some Shimura varieties over finite fields* (1992), Lemma 18.1, pp. 439–440, one needs the new global form to recover a prescribed local class. This module gives the $p$-adic transport for `VirtualReference` in the regular division setting, using the commutant comparison `HarrisKottwitzVirtualChangeCommutantStatement`.

`VirtualDatum.localReframe` sends a unit $z$ in the local tensor algebra of commuting endomorphisms to its action on the rational Dieudonné module. The action of the inverse tensor unit is its inverse. In `VirtualReference.matchesAtP_of_equivalent`, suppose the frame uses $b'$ and the prescribed global change is $b$. The commutant comparison writes

$$
1\otimes b'=a\cdot((1\otimes b)\overline z z).
$$

Use the action of $z$ to precompose the frame. The commutant property gives compatibility with the algebra action and the descent endomorphism. The local action also commutes with semilinear Frobenius. The reference adjoint equation applied to $\overline x,x$ gives the hypothesis of `localPullAction_norm` because conjugation is involutive.

For any nonzero rational $q$, the operator of the form changed by $q b$, evaluated after transport in both slots, is $q/j(a)$ times the operator of the change by $b'$. Here $j$ embeds $\mathbf Q_p$ in the Witt fraction field. `IsVirtualFrame.transport` absorbs this factor into the frame multiplier, keeping the given Dieudonné data and period.
