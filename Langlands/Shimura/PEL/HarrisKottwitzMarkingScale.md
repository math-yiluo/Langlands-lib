# A positive rational normalization of a crystalline polarization

For a perfect field $k$ of characteristic $p$, write $W=W(k)$ and $QW=\operatorname{Frac}(W)$. The structure `VirtualDatum.CrystalFrame.RationalScale` expresses $a\in QW^\times$ as $qu$ with $q\in\mathbf Q_{>0}$ and $u\in W^\times$. To construct `rationalScale`, write the fraction as a quotient of two nonzero Witt vectors. The factorization `WittVector.exists_eq_pow_p_mul'` expresses each as a nonnegative power of $p$ times a unit. The quotient of the powers gives $q$, and the quotient of the units gives $u$.

Let $a$ be the scale of a crystalline comparison and $\mu$ its rational polarization. The map `normalized` is $q^{-1}\mu$, a rational polarization by `normalized_polarization` and positivity of $q^{-1}$. For the associated lattice $N$, `normalized_perfect` proves that a rational functional is integral on $N$ exactly when its image under the frame operator of $q^{-1}\mu$ lies in $N$.

Indeed, `lattice_spec` gives this equivalence for the original frame operator multiplied by $a^{-1}$. By the scalar law for rational pullback and $q^{-1}=ua^{-1}$, the operator of the new polarization differs from that test by multiplication by a Witt unit, which preserves membership in the lattice in both directions. This gives a rational version of the linear algebra normalization of `HarrisKottwitzMarkingCrystal`.
