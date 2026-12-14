# Lattice bounds for dual Frobenius

Write $F$ for rational Dieudonné Frobenius, $V$ for Verschiebung, and $\Phi$ for the descended dual Frobenius of `HarrisKottwitzDualPeriodForm`. Assume that the virtual operator commutes with $F$. The map $\Phi$ is bijective. On the full dual, its inverse sends $x$ to $z\mapsto\sigma^{-1}(x(Fz))$. Any preimage of a period functional satisfies the period condition by commutation and injectivity of dual Frobenius.

For the lattice $\Lambda$ of `HarrisKottwitzDualPeriodLattice`, assume the period basis comes from a Witt basis and period integers are detected by the Witt ring. Then
$$
p\Phi\Lambda\subseteq\Lambda\subseteq\Phi\Lambda.
$$
Indeed, the coordinate criterion becomes integrality of evaluations at all integral vectors. Since Witt Frobenius preserves and reflects integrality, the inverse formula shows that $\Phi^{-1}$ preserves the lattice. For the other inclusion, $FV=p$ gives
$$
p(\Phi x)(z)=\sigma(x(Vz)).
$$
This is integral for integral $x,z$. Dividing by $p$ gives `fixedF_integral_iff`, which tests membership of $\Phi x$ in the lattice by divisibility of the evaluations on the image of Verschiebung.
