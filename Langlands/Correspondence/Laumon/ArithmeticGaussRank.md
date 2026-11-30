# The geometric Gauss line has rank one in degree zero

Throughout, \(k\) is a finite field, \(\ell\) is a prime different from
the characteristic of \(k\), and coefficients are in the algebraic
closure \(E\) of \(\mathbf Q_\ell\). Let \(n>0\) be an integer with a
chosen primitive \(n\)-th root of unity \(\zeta_0\) in \(k\), let
\(\chi\) be a character of \(\mathbf Z/n\) with values in \(E\), and
let \(\psi\) be an additive character of \(k\) with values in \(E\).
Both declarations of this module take the hypotheses `χ ≠ 1` and
`ψ ≠ 1`.

Let \(\bar k\) be `AlgebraicClosure k`, let
\(\pi\colon\operatorname{Spec}\bar k\to\operatorname{Spec}k\) be the
morphism of the algebra map, and let \(L\pi^*\) be the derived pullback
from the derived category of modules over the condensed coefficient
ring of \(\operatorname{Spec}k\) to that of \(\operatorname{Spec}\bar
k\). Write \(G(\chi,\psi)\) for the arithmetic Gauss line
`gaussLine k ℓ n hζ₀ χ ψ` on \(\operatorname{Spec}k\): the compact
pushforward along the structure morphism of the punctured affine line
of the derived tensor product of the Kummer line \(\mathcal K_\chi\)
with the restriction of the Artin–Schreier line \(\mathcal L_\psi\),
shifted by one.

## The product over the algebraic closure

Assume `χ ≠ 1` and `ψ ≠ 1`, and let \(z\in\bar k\) satisfy
\(z^n=-1\). Then `geometricGaussProductIso` is an isomorphism in the
derived category of modules over the condensed coefficient ring of
\(\operatorname{Spec}\bar k\)
\[
  L\pi^*G(\chi^{-1},\psi)\otimes L\pi^*G(\chi,\psi)\;\simeq\;\mathbf 1 ,
\]
where \(\mathbf 1\) is the monoidal unit. It is the composite of the
following isomorphisms.

- The Gauss lines are the underlying objects of the bounded
  constructible complexes `boundedConstructibleGaussLine`
  (`boundedConstructibleGaussLineObjIso`), and \(L\pi^*\) is monoidal,
  so the left-hand side is \(L\pi^*\) of the underlying object of the
  product of the two bounded constructible Gauss lines.
- The product formula `boundedConstructibleGaussProductIso` on
  \(\operatorname{Spec}k\), which uses both `χ ≠ 1` and `ψ ≠ 1`,
  identifies that product with
  \(i_{-1}^*(j_!\mathcal K_\chi)\otimes E(-1)\). Here \(j\) is the
  inclusion of the punctured line in the affine line, \(i_{-1}\) is
  the rational point \(-1\) of the affine line, and \(E(-1)\) is the
  Tate twist `boundedConstructibleTateTwist ℓ (fourierBase k) (-1) 0`.
- By monoidality again, \(L\pi^*\) of this object is
  \(L\pi^*\bigl(i_{-1}^*(j_!\mathcal K_\chi)\bigr)\otimes
  L\pi^*E(-1)\).
- The first factor is isomorphic to the unit by
  `geometricKummerNegativeOnePointIso`, which uses the root \(z\); the
  second factor is isomorphic to the unit by
  `geometricTateTwistZeroIso`. The product of two units is the unit.

The isomorphism depends on the root \(z\).

## The rank clause

Assume `ψ ≠ 1` and `χ ≠ 1`. The theorem
`nonempty_gaussLine_geometric_iso` states that \(L\pi^*G(\chi,\psi)\)
is isomorphic to the regular module over the condensed coefficient
ring of \(\operatorname{Spec}\bar k\) placed in degree zero:
\[
  L\pi^*G(\chi,\psi)\;\simeq\;\Lambda_{\operatorname{Spec}\bar k}[0].
\]
So, over the algebraic closure, the Gauss line of a nontrivial
character and a nontrivial additive character has rank one and is
concentrated in degree zero.

The proof has four steps.

1. Since \(\bar k\) is algebraically closed and \(n>0\), there is
   \(z\in\bar k\) with \(z^n=-1\). With it,
   `geometricGaussProductIso` gives
   \(L\pi^*G(\chi^{-1},\psi)\otimes L\pi^*G(\chi,\psi)\simeq\mathbf 1
   \simeq\mathbf 1[0]\).
2. Both factors are bounded constructible: they are derived pullbacks
   of underlying objects of bounded constructible complexes
   (`boundedConstructible_leftDerivedUpperStar_obj_of_scheme` of the
   dependency). The field \(\bar k\) is separably closed of prime
   characteristic different from \(\ell\). So
   `exists_iso_shift_tensorUnit_of_tensor_iso` of the module
   `GeometricPointInvertible` gives integers \(m\), \(m'\) with
   \(m+m'=0\), \(L\pi^*G(\chi^{-1},\psi)\simeq\mathbf 1[m]\) and
   \(L\pi^*G(\chi,\psi)\simeq\mathbf 1[m']\).
3. The unit is the regular module in degree zero
   (`DerivedCategory.singleFunctorObjUnitIso`), and it is not a zero
   object (`not_isZero_shift_tensorUnit`). The theorem
   `gaussLine_geometric_shift_le` of the module
   `ArithmeticGaussDegreeZero`, which needs `ψ ≠ 1` and holds for
   every character of \(\mathbf Z/n\), applies to \(\chi^{-1}\) and to
   \(\chi\) and gives \(m\le 0\) and \(m'\le 0\).
4. From \(m+m'=0\), \(m\le0\) and \(m'\le0\) it follows that
   \(m'=0\), so \(L\pi^*G(\chi,\psi)\simeq\mathbf 1[0]\simeq
   \Lambda_{\operatorname{Spec}\bar k}[0]\).

## Origin

The statement is the rank and concentration part of Laumon 1987,
Proposition (1.4.3.2)(i), p. 150: for \(\chi\) and \(\psi\) nontrivial
the complex \(G(\chi,\psi)\) is, geometrically, of rank one and placed
in degree zero. Laumon obtains it from SGA 4½, *Sommes
trigonométriques*, (4.3)(i), which computes the compactly supported
cohomology of \(\mathcal K_\chi\otimes\mathcal L_\psi\) on the
punctured line. The proof here follows a different route. It does not
compute that cohomology: it shows that the geometric Gauss line is
invertible for the tensor product, by the product formula with the
Gauss line of \(\chi^{-1}\); that an invertible bounded constructible
complex over a separably closed point is a shift of the unit; and that
the shift is zero: the compactly supported cohomology of a lisse sheaf
on the punctured line vanishes in degrees \(\le 0\), which excludes a
positive shift for each of the two factors, while the two shifts add up
to zero. This module does not
compute the action of Frobenius on the Gauss line.
