# Conjugation of a weighted Lie integral and ramified cancellation

`LieIntegralPinning.ramified_value_zero` combines the [integral torus
construction](LieIntegralPinning.md) with [permutation of rational Lie
classes](LieClassConjugation.md). It proves that the matching class
contributes zero under the following assumptions.

* Use the ambient and integral pinnings with the indicated actions on the
  factor space. The centralizer torus splits over $E$ and uses the positive
  pairing at $s$. The inverse of an inertia element acts on the enlarged
  twisted lattice by an element outside the dual root Weyl group at $s$.
* The points $X_i$ in the [weighted integrals](StableMeasure.md), realized
  geometrically by $f$, meet the rational orbits in the matching stable
  class exactly once. The coefficient of the term at $X_i$ is
  $\Delta(f(X_i))$.
* For an integral rational point realizing a fixed unit $q$ of the
  ambient torus, whenever $q\cdot f(X_i)$ and $f(X_j)$ are rationally
  conjugate, the two terms have transport data as described below.

## Change of variables

`LieSumData.TermTransport` consists of an automorphism $\alpha$ of the
integration group, a compatible Lie equivalence $e$ preserving the test
lattice, and an element $r$ acting by a Lie equivalence with
$r\cdot e(X_i)=X_j$. The rule on left quotients
\[
  [g]\longmapsto[r\alpha(g)]
\]
must be a measure-preserving measurable equivalence. At corresponding
cosets the families of vertices must differ by a common translation,
which can depend on the coset.

`lieDiscriminant_equiv` transports the kernel of the adjoint map by a
Lie equivalence. On the quotient the two induced maps are conjugate, so
their determinants agree. This applies successively to $e$ and the action
of $r$. The translated quotient representative gives
\[
   (r\alpha(g))^{-1}\cdot X_j=e(g^{-1}\cdot X_i),
\]
so the lattice indicators agree. `weightTransport` at unit dilation and
unchanged real measure proves equality of the Arthur weights. Pullback of
the integral along the given equivalence now proves `term_eq`.

## Cancellation

Choose the detecting fixed unit and lift from `LieAmbientPinning.exists_nontrivial`
and descend the unit into the integral model. The compatibility of the
adjoint actions identifies the translated classes. For each pair of
corresponding representatives `term_eq` supplies exactly the integral
invariance needed by `LieSumData.value_zero`. This proves the weighted sum
vanishes without assuming equality of the individual integrals.

This is a change-of-variables criterion for J.-L. Waldspurger, *À propos du
lemme fondamental pondéré tordu*, §5.4 (6), pp. 154–155
(`waldspurger-2009-twisted-weighted-fl`). Its use for a given diagram
requires the geometric and measure data above.
