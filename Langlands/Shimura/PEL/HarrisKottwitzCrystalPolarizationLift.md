# Lifting a rational polarization from the Witt lattice

`crystalPolarizationLift` proves `CrystalPolarizationLiftStatement`.
Let $M$ and $N$ be the integral Dieudonné modules of the towers of $B$
and its dual, respectively. Write $W$ for the Witt ring and $L$ for its
fraction field. The isomorphism $i$ of towers gives an integral equivalence
$e:M^*\to N$ by `weilDualLift`. With $e_L$ its extension to the rational
dual, the frame operator is $T=\mu^*\circ e_L$, where the pullback
$\mu^*$ goes from $N_L$ to $M_L$ by contravariance.

## Integrality in both directions

Every $x\in N$ is $e(\ell)$ for an integral functional $\ell$ on $M$.
By `dual_baseChange_iff`, its extension $\ell_L$ takes integral values on
$1\otimes M$. The forward lattice implication gives
$T(\ell_L)\in 1\otimes M$. By `extendDualLift_baseChange` this vector
is $\mu^*(1\otimes x)$.

Take the rational inverse $g$ of $\mu$ from
`exists_inverse_of_isRationalPolarization`. For $x\in M$,
`frameOperator_bijective` gives $\varphi$ with $T\varphi=1\otimes x$.
The reverse implication and `dual_baseChange_iff` express $\varphi$ as
$\ell_L$ for an integral $\ell$. Functoriality and the inverse identity
now give

$$
g^*(1\otimes x)=g^*\mu^*e_L(\ell_L)=e_L(\ell_L)=1\otimes e(\ell).
$$

## Passing to the localized category

For each rational map, `exists_ofHom_of_rationalMap_integral` turns
preservation of the Witt lattice into an integral map of towers.
`pDivisibleGroupPrimeLocalReflection` then gives a homomorphism with
coefficients in $\mathbb Z_{(p)}$. The two lifts are inverse because
`homPToHom0` is injective over a field. Indeed `homFiniteFreeField`
makes the integral Hom group free, so tensoring with it preserves the
injection $\mathbb Z_{(p)}\hookrightarrow\mathbb Q$.

Every integer coprime to $p$ is a unit on $\operatorname{Spec} k$.
Applying `primeToPIsogenyPresentationOfAway` at the identity geometric
point writes the lift of $\mu$ with denominator $m$ prime to $p$ and an
actual prime-to-$p$ isogeny as numerator. By rational polarization there
is an actual polarization $f$ representing $d\mu$ with $d>0$. The
numerator represents $(m/d)f$, so `isPolarization_of_positive_rational_multiple`
makes it a polarization. This supplies the required numerator while the
localized map still rationalizes to $\mu$.
