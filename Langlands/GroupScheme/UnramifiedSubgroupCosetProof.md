# Correcting a transporter by an integral subgroup

`unramifiedSubgroupCoset` proves `UnramifiedSubgroupCosetStatement`. Let
$K/F$ be the maximal unramified extension, $j:H\to G$ the given
monomorphism, and $N$ the model over $\mathcal O_K$.

1. Apply `IntegralModel.unramifiedSmoothModelDescent` using the stability
   of the integral points of $N$. This gives a smooth model $M$ over
   $\mathcal O_F$ whose unramified base change is isomorphic to $N$ over
   the identity on the generic fibre. Hence the integral point subgroups
   agree and `hasConnectedSpecialFibre_of_unramified_iso` gives connected
   special fibre for $M$.
2. Using `baseChangeCoeffEquiv`, work with coefficient points of the
   original groups. Choose a finite unramified Galois subextension $E/F$
   and $x_E\in G(E)$ representing the given $g\in G(K)$.
   For $\sigma\in\operatorname{Gal}(E/F)$, put
   $z_\sigma=x_E^{-1}\sigma(x_E)$. Lifting $\sigma$ to $K$ and using the
   coset hypothesis produces an integral point of $H(K)$ above $z_\sigma$.
3. The lemma `lift_over_field` shows that this point is defined over $E$.
   Indeed, every conjugate over $E$ has the same image, so monicity makes
   the lift fixed. `GaloisPoint.relativeAlgebraicDescend` descends the lift
   and injectivity of scalar extension verifies its image. Integrality of
   the coordinates descends by `hasIntegralCoordinates_of_relativeExtend`.
   The resulting $c_\sigma\in H(E)$ satisfy the crossed homomorphism law
   because their images do and $j$ is injective on points.
4. `localUnramifiedIntegralCocycleVanishing` applied to $M$ gives an
   integral $f\in H(E)$ with $c_\sigma=f\sigma(f)^{-1}$. Thus $x_Ej(f)$
   is fixed and descends to $G(F)$. Extending the coordinates of $f$ to
   $K$ preserves integrality. The rational-point equivalences identify
   the extended product with $g$ times the image of this integral point.
