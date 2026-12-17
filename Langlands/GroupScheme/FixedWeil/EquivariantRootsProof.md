# Proof of the lifting of equivariant roots

`Langlands.GroupScheme.FixedWeil.equivariantRoots` proves `EquivariantRootsStatement` for any abelian group $X$. Transitivity and finiteness of $W$ give finitely many algebra maps $C\to K$. For each $x\in X$ prescribe at $p\circ w$ the root $\chi(wx)$. If $p\circ g=p\circ f$, then $gf^{-1}$ stabilizes $p$, so $\chi(gx)=\chi(fx)$.

First interpolate arbitrary values at the finitely many maps. As in the interpolation argument of `Langlands.GroupScheme.FixedWeil.RankProof`, separate one map from each other map by a translated and scaled algebra element. Multiply the separating elements and sum the resulting functions with the desired coefficients.

For an interpolant $a$ of the prescribed roots, $a^n-Q(x)$ vanishes at every map. As $C$ is finite over the algebraically closed field $K$, `StabilizerImageDichotomy.isNilpotent_of_forall_algHom` shows that the difference is nilpotent. Thus $a^n$ and $a$ are units. Since $n$ is nonzero in $K$, the polynomial $Z^n-Q(x)$ has invertible derivative at $a$. Now `Polynomial.existsUnique_nilpotent_sub_and_aeval_eq_zero` supplies a unique root differing from $a$ by a nilpotent. This is equivalent to prescribing all its residues. The root is a unit since its power is a unit.

Products of lifted roots have the prescribed powers and residues for sums in $X$. The same uniqueness argument applied to the identity and the translates by $W$ gives an equivariant character. Any other such lift has the same residues by equivariance, hence agrees everywhere.
