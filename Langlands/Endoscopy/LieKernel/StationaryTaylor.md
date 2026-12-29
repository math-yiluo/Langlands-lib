# Uniform Taylor estimates for inverse conjugation

The local phase in Waldspurger, *Une formule des traces locale pour les algèbres de Lie p-adiques* (1995), VIII.2–4, requires a second order expansion along the orbit. `Stationary.conjugation_estimate` gives a Banach algebra version with bounds uniform in the orbit variable. The estimates for the exponential series follow the partial-sum method used for products in `Tempered.ExponentialProductProof`.

Write $u=\exp x$ and suppose $uw=zu$. In a sufficiently small neighborhood of zero, multiplication on the left by $u$ preserves norms since $\|u-1\|<1$. Write $c=zx-xz$, $d=(cx-xc)/2$ and $s=u-1-x-x^2/2$. The identity

$$u(w-z-c-d)=zs-sz-(u-1-x)c-(u-1)d$$

reduces the cubic estimate to the quadratic and cubic remainders of the exponential series. The ultrametric inequality bounds the commutator by the product of the norms. The analogous identities with fewer terms give the linear displacement bound and the quadratic bound after subtracting $c$. All three remainders are bounded by constants times $\|z\|$ times the corresponding power of $\|x\|$.
