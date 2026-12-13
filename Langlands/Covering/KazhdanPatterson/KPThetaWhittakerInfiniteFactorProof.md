# Replacing the infinite factor of a spherical exceptional Whittaker coefficient

`kpThetaWhittakerInfiniteFactor` proves `KPThetaWhittakerInfiniteFactorStatement` for the cover of $\mathrm{GL}_{r+1}$ over a totally imaginary number field. For a fixed additive character $\psi$ as in the statement, the same archimedean function works for all spherical residues and all allowed evaluation points. The resulting section may depend on the residue and the evaluation point, and the coefficient identity holds simultaneously on the finite cover.

## Choice of the common factor

The continuous splittings and the common inducing weights and parameters come from `KPComplexInducingParameters`. The spherical expansion expresses a section as a sum of products in which all complex factors can be changed together while retaining the finite factor and the level invariance. Write $s_v$ for the inducing parameter at $v$ and $b_v$ for the scale of the restriction of $\psi$ with the sign used in the Whittaker integral.

At each complex place choose a compact-finite flat family $B_v$ whose continued Jacquet integral at the identity is nonzero at $s_v$. This uses `exists_kpComplexKFiniteFlatFamily_openCellIntegral_ne_zero` and the change of coordinates in `kpScaledIntegral_eq`. Write $C_v$ for that continuation. By `exists_kpComplexCommonFactor`, genuineness extends the product of the $B_v(s_v)$ from the split image to a single function $a$ on the cover that accounts for the kernel as well.

## Changing the evaluation point

For a product section $f$ with families $F_v$, take the replacement $g$ with families $B_v$ and the same finite part. Let $A_v$ continue the scaled Jacquet integral of $F_v$ evaluated at $t_v$. Put $T(f)=W_\psi(\theta f)$ and denote the lift of the complex tuple by $J(t)$. The translated residue comparison gives

$$
T(f)(hJ(t))\prod_v C_v(s_v)=T(g)(h)\prod_v A_v(s_v)
$$

for every finite $h$. Multiplying $g$ by the ratio of the product on the right to the nonzero product on the left gives the desired section. This scalar is independent of $h$. The residue is linear on the compact-finite sections and its values are continuous and rationally invariant, so the Whittaker integral is linear on them. Induction over the span now proves `replace_split_argument`. In the addition and scaling steps only the finite function in the factorization changes.

## The level and the kernel

Use `exists_spherical_lift_kFinite` to lift the given spherical vector to a spherical section $f$. For an allowed argument $e$, lift its finite coordinates by the level homomorphisms, with identity at infinity. The resulting element $k$ lies in the prescribed lifted level away from the finite set. The element $ek^{-1}$ has trivial finite projection. Removing its split complex lift leaves a central element $z$, so $e=J(t)zk$.

Right level invariance removes $k$ inside the Whittaker coefficient. Finite equivariance of the exceptional residue applies to $z$, and genuineness makes the corresponding translation of $f$ a scalar multiple of $f$. Apply `replace_split_argument` to that multiple. The complex tuple has entered only as an evaluation argument, so the proof requires no stability of compact-finiteness under arbitrary archimedean translations. The finite-place rank assumption is unused.
