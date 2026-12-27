# Quasi-split realization of a prescribed based action

`DiagramPinnedFormStatement` is a field realization lemma for the construction of the barred endoscopic group in Waldspurger, *À propos du lemme fondamental pondéré tordu*, §5.3, pp. 150–151. That application uses the based datum of the neutral subsystem on the covering lattice. The formulation here isolates the general characteristic-zero descent needed to pass from a based action to a field group.

Let $F$ be a field of characteristic zero, let $\Omega$ be its separable closure and let $A$ be a finite reduced based root datum, including its full character and cocharacter lattices. Take a homomorphism $\rho$ from $\operatorname{Gal}(\Omega/F)$ to the based automorphisms of $A$. Suppose it is trivial on the subgroup fixing a finite intermediate extension pointwise. The extension need not be Galois.

The assertion is that there exist a quasi-split group over $F$ with geometric pinning data `h` on a torus defined over $F$, and a root datum equivalence $e$ from its geometric datum to $A$, identifying the simple sets. On cocharacters put $u=e.\mathrm{coweightEquiv}^{-1}$. For every Galois element $\sigma$ the required identity is

$$u\bigl(\sigma_{h,*} y\bigr)=\rho(\sigma)_*u(y).$$

Here both actions are by the inverses of the contravariant coweight maps. The action on the left is the star action of the pinning. This formulation allows the ordinary action on the chosen torus to differ by a Weyl correction. The conclusion includes no matching data, class parametrization or Lie parameter.
