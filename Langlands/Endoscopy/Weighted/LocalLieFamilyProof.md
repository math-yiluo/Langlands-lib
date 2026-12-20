# Proof of the pointwise local Lie family statement

This module proves `LocalLieFamilyStatement` from
`Langlands.Endoscopy.Weighted.LocalLieFamily` as the theorem
`localLieFamily`. The statement is the pointwise input to the local
integrals of Halleck-Dubé, *The weighted fundamental lemma for non-split
groups*, arXiv:2611.26750v1, §§16.1–16.6. Fix local Levi data
`C : LocalLevi π ρ S` with Levi $i : M\to G$, a real frame $e$, a
bijective height evaluation, root maps $r$, a regular parameter $b$, a
toral point $X$ above $b$ and a rational Lie vector $y$ of $M$ that
represents $X$ in the sense of `RationalPinned.Represents`. The theorem
produces a `LocalOrbit C.i y` and a standard system of measures on it.

The mathematical route is the one sketched in the statement's page: an
ambient-regular Cartan vector has the same torus centralizer in $M$ and in
$G$, rational classes are controlled by torus cohomology, and the
standard measures exist by `LocalOrbitStandardStatement`. Below, $K$ is
the separable closure of $F$.

## Two lemmas on geometric points

- `GeometricLie.exists_torus_point_of_full`: let $j_0 : T_0\to G$ be a
  map from a commutative group scheme and let $w$ be a vector in the Lie
  kernel of $G$ over $K$ such that `FullToralCentralizer K j₀ w` holds.
  Every $u\in G(K)$ with $\operatorname{Ad}(u)w=w$ is $j_0(s)$ for some
  $s\in T_0(K)$. The proof moves $u$ and $w$ to the base change $G_K$
  with `Lie.affineBaseChangeEquiv` and `Lie.kernelBaseChangeEquiv`. There
  $u$ lies in the centralizer of $w$ (`Lie.mem_elementCentralizer_adjoint_iff`
  and `Lie.kernelBaseChangeLinearEquiv_adjoint`), and the second component
  of `FullToralCentralizer` identifies this centralizer with the range of
  $j_{0,K}$.
- `GeometricLie.mem_range_of_extend_eq`: let $K/F$ be Galois, let
  $i : M\to G$ be a monomorphism of affine group schemes and let
  $h\in G(F)$. If the extension of $h$ to $G(K)$ equals $i(n)$ for some
  $n\in M(K)$, then $h$ lies in the image of $M(F)$. Since $i$ is a
  monomorphism and $h$ is Galois-fixed (`GaloisPoint.conjugate_extend`),
  $n$ is fixed by every automorphism of $K/F$. Then
  `GaloisPoint.mem_range_extend_iff_algebraic` makes $n$ the extension of
  a rational point $n_0$, and `GaloisPoint.extend_injective` gives
  $i(n_0)=h$.

## The local orbit

`LocalLevi.exists_localOrbit` builds the three fields of `LocalOrbit`
from the representatives `GeometricLie.representatives K C.M y`.

1. **Finitely many Levi classes** (`LocalLevi.finite_leviClasses`). The
   representation hypothesis gives a toral vector $\xi$ of the Levi
   pinning with unit root discriminant and a point $g\in M(K)$ with
   $\operatorname{Ad}(g)y_K$ equal to the image of $\xi$.
   `GeometricLie.full_of_pinning`, with `GeometricLie.weylUnitCentralizer`
   and the invertibility of the Levi Weyl order (`C.weylM`), shows that the
   Levi pinned torus is the full centralizer of $\operatorname{Ad}(g)y_K$.
   `GeometricLie.toralConjugation` then gives a torus $T$ over $F$ and a
   map $T\to M$ that represents the centralizer of $y$. Local Tate–Nakayama
   duality for $T$ (`torusDuality`) and the second part of
   `GeometricLie.weight` give finiteness of `LeviClasses y`.
2. **Closed stabilizers** (`LocalLevi.isClosed_stabilizer`). The
   stabilizer in $G(F)$ of any rational Lie vector of $G$ is closed by
   the first part of `RationalLie.stabilizerStatement`.
3. **Stabilizers inside the Levi** (`LocalLevi.stabilizer_le_range`). Let
   $a$ be a class with representative $d\in M(K)$. Let $w_0=i(\operatorname{Ad}(d)y_K)$,
   so that $w_0$ is the extension of the rational point
   `GeometricLie.point K C.M C.i y A a` (`GeometricLie.point_eq`). Let $h$
   be in its stabilizer in $G(F)$, and write $h_K$ for its extension.
   Then $h_K$ fixes $w_0$. Put $m=gd^{-1}\in M(K)$. Then
   $\operatorname{Ad}(i(m))w_0$ is the image in $G$ of the Levi toral
   vector $\xi$. By `C.commutes` this is the image of the matching toral
   vector $\xi_Q$ of the ambient pinning, transported through the
   identification `C.torus` of the two tori. The point $X$ is regular
   because $b$ is regular (`toralRegular_of_toralOrbit`, which uses
   `leviWeyl_univ` and `weylPoint_root`). The lattice coordinates
   (`C.lattice`, `C.A.coordinates_apply`) show that $\xi_Q$ is tangent to
   the ambient coordinates of $X$. `C.A.unit_discriminant` makes the
   ambient root discriminant a unit. `GeometricLie.full_of_pinning` for the
   ambient pinning, with `C.weylG`, then shows that the ambient pinned torus
   is the full centralizer of $\operatorname{Ad}(i(m))w_0$. This torus is
   affine because it is isomorphic to the Levi torus
   (`LocalLevi.isAffineHom_ambientTorus`). The conjugate $i(m)h_Ki(m)^{-1}$
   fixes this vector, so `GeometricLie.exists_torus_point_of_full` writes
   it as the image of an ambient torus point $s$. Transporting $s$ back
   through `C.torus` and the Levi pinning gives $n'\in M(K)$ with
   $i(n')=i(m)h_Ki(m)^{-1}$, so $h_K=i(m^{-1}n'm)$. Finally $C.i$ is a
   closed subgroup, being the composite of the closed Levi and parabolic
   inclusions of the chart `C.parabolics.chart 0`. Hence it is a
   monomorphism, and `GeometricLie.mem_range_of_extend_eq` puts $h$ in
   the image of $M(F)$.

## The main theorem

`localLieFamily` introduces the data of the statement, obtains a local
orbit $O$ from `LocalLevi.exists_localOrbit`, and takes the standard
measures from the existence part of
`localOrbitStandard C e h c r X y O hy`, the proof of
`LocalOrbitStandardStatement` in
`Langlands.Endoscopy.Weighted.LocalOrbitStandardProof`.
