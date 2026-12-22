# Derived group and maximal torus on geometric tests

Let $J$ and $G$ be connected reductive groups over $k$, with derived
groups $P$ and $D$. Let $e$ be an isomorphism from $J$ to $G$ over
$\bar k$. Given a test scheme $V$ over $k$ with a map to
$\operatorname{Spec}\bar k$, `GeometricProductStatement` asserts

* $e(P(V))\subset D(V)$, and
* for every maximal torus $T\subset J$ over $k$,
  $G(V)=e(T(V))D(V)$.

The notation uses the chosen map to evaluate $e$. Both inclusions of
derived groups in the ambient groups are specified as morphisms.

This is a form of the product argument for nonemptiness of the
transporter in Kottwitz, *Stable trace formula: elliptic singular
terms* (1986), §6.2, p. 381. The test in that application is the
spectrum of $\bar k\otimes_k\mathbb A_k$ for a number field $k$.
When $T$ contains the reference element, the torus factor centralizes
its image, so the derived factor alone can carry an element to that
image. The all-test statement comes from surjectivity on cocharacters
of the map from a maximal torus to the cocenter over a splitting field.
