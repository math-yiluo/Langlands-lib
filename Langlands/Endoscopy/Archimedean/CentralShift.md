# The normalized central shift

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, IV.1.1–2, pp. 424, 427–428, choose $\widetilde\mu(\omega)$ in the image of $1-\theta$ on the central dual by requiring
$$
  (\theta^{-1}-1)\widetilde\mu(\omega)=\mu(\omega).
$$
`CentralShiftStatement` gives a Lie algebra formulation suitable for comparing the affine spaces of spectral parameters.

For a complex Lie algebra $L$, `centralDual L` consists of complex linear forms annihilating brackets. For a reductive algebra these are the forms on its center extended by zero on the derived algebra. Write $T$ for `centralPullback E`, precomposition by a Lie automorphism $E$, which realizes the inverse dual action. The image of $T-1$ equals that of $1-T^{-1}$ since $T$ is invertible. `IsCentralShift E η δ` means $\delta$ belongs to this image and $(T-1)\delta=\eta$.

Take a real reductive model of inner type and a point $p$ of a twisted space. Suppose its adjoint action has differential $A$ in the sense of `IsTwistedDifferential`. Put $E=A_{\mathbb C}$ on the complexified Lie algebra. Any other complex Lie automorphism inducing the same map on the enveloping center has the same central pullback. In particular this allows the use of a Cartan representative when calculating the shift.

Suppose $n>0$ and the $n$th iterate of the adjoint action at $p$ fixes every element of the group center. Then $T^n=1$. Let $\omega$ be a complex character trivial on the identity component of the fixed subgroup of that center, and let $\eta$ be a central form giving its derivatives at zero along all real one-parameter groups. There exists a unique $\delta$ satisfying `IsCentralShift E η δ`.

Indeed inner type makes central Lie vectors exponentiate into the group center, and differentiation passes the finite-order condition to them. The cyclic sum of each such vector is fixed and exponentiates along a path in the fixed center. Thus the sum of the first $n$ pullbacks of $\eta$ vanishes on the Lie center, hence everywhere. The difference operator is invertible on the kernel of this cyclic sum. This step uses only the specified derivatives and the central conditions on $\omega$.
