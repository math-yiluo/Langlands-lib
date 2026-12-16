# Stability and the period equation for a marked lattice

Use a crystalline comparison $\eta$ with period $d$ and a rational polarization. Write $N$ for its evaluation lattice, $\Lambda$ for the period reference lattice, $F,V$ for the rational Dieudonné operators, $T$ for pullback by the rational endomorphism $\pi$, and $\Phi$ for `virtualPhi`. The structure `VirtualDatum.CrystalFrame.LatticeStability` records fullness, stability under $F,V$ and pullback by the order, and the equality $F^d(N)=T(N)$.

`lattice_stability` derives these properties assuming $T$ surjective, $p\Phi(\Lambda)\subseteq\Lambda$ and $\Lambda\subseteq\Phi(\Lambda)$. Fullness is part of `lattice_spec`. For $x=\Phi(y)$ with $y\in\Lambda$, the comparison gives $\eta(x)(Fz)=\sigma(\eta(y)(z))$. For Verschiebung one has $\sigma(\eta(x)(Vz))=\eta(p\Phi(x))(z)$ by $FV=p$. Witt Frobenius both preserves and reflects integrality by `sigma_integral`. The original order preserves the period reference lattice by induction on the coefficient span from `order_mul_mem_lattice`. Compatibility with the left action then gives stability of $N$ under the corresponding pullbacks.

The image equation uses `lattice_period_iff`. If $F^d u=Tv$, iteration of the Frobenius identity followed by descent gives

$$\eta(x)(v)=\eta(\Phi^d x)(Tv)=\sigma^d(\eta(x)(u)).$$

Thus $u\in N$ exactly when $v\in N$. Surjectivity of $T$ gives the forward image inclusion, and bijectivity of rational Frobenius gives the reverse one. This argument is a consequence of the two frame identities and uses no determinant condition.
