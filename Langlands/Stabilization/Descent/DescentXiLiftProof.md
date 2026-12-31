# Proof of the fixed component count for a central extension

`descentXiLift` implements the component calculation in Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2, VII.5.8(3), pp. 828–829.

For the injection $i$, restrict the projection $\pi$ to the stabilizer of the lift and factor through $\pi_1$ by the first isomorphism theorem. Equality of the two kernels gives injectivity. The Galois translate of a lift in the stabilizer is again in the stabilizer, so the formula for $i$ on representatives gives equivariance.

Write $c(x)$ for the unique translation taking $e$ to $x\cdot e$. The two commuting actions give $c(xy)=c(y)c(x)=c(x)c(y)$. The connected kernel fixes $e$, so this homomorphism descends through $\pi$ to $d$. Translating the defining equality by $\sigma$ and using uniqueness proves equivariance. The displacement is trivial precisely for representatives in the stabilizer. Injectivity of $i$ then shows that every fixed component in $\ker d$ comes from a fixed component upstairs.

The equation $\sigma\pi(x)=\pi(x)$ is equivalent to $x^{-1}\sigma(x)\in\ker\pi$. Thus a representative of a fixed component gives a stable conjugator, and a stable conjugator gives a fixed component with the required displacement. This identifies the image on fixed components with `stableFix`. Finally `count` restricts $d$ to $Q^\Gamma$ and applies `Subgroup.card_ker_mul_card_range`. Embedding the kernel back in $Q$ identifies it with the image of $Q_1^\Gamma$ under the injection.

Since $Q$ is finite, the image of $Q^\Gamma$ is finite. Thus the kernel and image count gives

$$
  |\operatorname{Fix}(X'_1)|\,|Q_1^\Gamma|=|Q^\Gamma|.
$$

Here the first factor counts rational central translations. In the other two factors the Galois condition is on the component, so a geometric representative suffices.
