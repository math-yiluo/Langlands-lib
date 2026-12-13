# Coroot lifts associated to the simple Gauss decomposition of GL₂

These identities derive from `kpSimpleGaussTorus_mul_left` and the torus
commutator pairing in the local double cover. Write $\gamma_t$ for
`kpSimpleGaussTorus` and $C$ for the central inclusion of the coefficients.
The lift $L(a)=\gamma_1^{-1}\gamma_{a^{-1}}$ projects to
$\operatorname{diag}(a,a^{-1})$ by the explicit coordinates of the two factors.
Thus `torusCommutatorPairing_kpRootDiagonal` gives
$[L(a),b]=C(H(a,b_1/b_0))$ for a torus element with coordinates $b_0,b_1$.

Take $x$ over $\operatorname{diag}(a^{-1},1)$. Applying the multiplication
formula for the Gauss factors at $b^{-1}$ and $1$ yields
$L(ab)=L(a)xL(b)x^{-1}$. The commutator of $L(b)$ with $x$ is $C(H(b,a))$.
Skew symmetry and exponent two give $H(b,a)=H(a,b)$, so `lift_mul` inserts
$C(H(a,b)^{-1})$ between $L(a)$ and $L(b)$.

Finally, when $b_1/b_0=y^2$, the element $b L(b_0)^{-1}$ projects to
$\operatorname{diag}(1,(yb_0)^2)$. It is central in the lifted torus by
`mem_center_of_torusUnits_eq_pow`. This proves `central_mul_lift`.
