# Principal roots and tame extensions of the maximal unramified field

Let \(K\) be `inertiaFixedField F`, the maximal unramified extension of
the non-archimedean local field \(F\) inside \(\Omega\), the separable
closure of \(F\). Write \(v\) for `sepClosureValuation F`, and \(A\) for
its valuation ring `sepClosureIntegers F`.

## Principal roots in local rings

Let \(R\) be a local ring and \(d\) a natural number that is a unit of
\(R\).

- `eq_of_pow_eq_of_sub_one_mem` shows that two principal units
  \(y, y'\) (meaning \(y-1\) and \(y'-1\) lie in the maximal ideal) with
  \(y^d = y'^d\) are equal. Both are roots of \(X^d - y'^d\), they are
  congruent modulo the maximal ideal, and the derivative \(d\,y^{d-1}\)
  is a unit at \(y\). So `IsLocalRing.eq_of_eval_eq_zero_of_not_isUnit_sub`
  applies.
- `exists_pow_eq_of_sub_one_mem` works over a Henselian local ring.
  It shows that every principal unit \(z\) has a principal \(d\)-th
  root. Hensel's lemma is applied to the monic polynomial \(X^d - z\)
  at the approximate root \(1\).
- `exists_isUnit_pow_sub_one` writes \(y^d - 1 = w(y-1)\) with
  \(w = 1 + y + \dots + y^{d-1}\). For a principal unit \(y\), \(w\) is
  congruent to \(d\), so \(w\) is a unit.

## Principal roots in the separable closure

The separable closure is separably closed, so its valuation ring is
Henselian (`sepClosed_henselian`). Let \(d\) be a unit of \(A\).

- `exists_principal_root` shows that for every \(z\) with \(v(z-1) < 1\)
  there is \(y\) with \(y^d = z\) and \(v(y-1) = v(z-1)\).
- `eq_of_principal_pow_eq` proves that such a root is unique among the
  elements \(y\) with \(v(y-1) < 1\).
- `isUnit_natCast_sepClosureIntegers` shows that \(d\) is a unit of
  \(A\) whenever the residue characteristic of \(F\) does not divide
  \(d\).
- `value_eq_of_addValue_eq` and `addValue_eq_of_value_eq` translate
  between the multiplicative valuation \(v\) and the normalized
  additive valuation `algebraicExtensionAddValuation F Ω`.

## Roots of unity of unit order

`mem_inertiaFixedField_of_pow_eq_one_of_isUnit` shows that a root of
unity \(x \in \Omega\) whose order \(k\) is a unit of \(A\) lies in
\(K\). Every element \(\sigma\) of the inertia group acts trivially on
the residue field. So \(\sigma x\) and \(x\) are \(k\)-th roots of unity
that are congruent modulo the maximal ideal, and
`eq_of_pow_eq_one_of_sub_mem` gives \(\sigma x = x\).
`mem_inertiaFixedField_iff` then places \(x\) in \(K\).
`exists_isPrimitiveRoot_inertiaFixedField` deduces that \(K\) contains
a primitive \(d\)-th root of unity whenever \(d\) is a unit of \(A\).

## Tame extensions are Kummer extensions

Let \(L\) be a finite intermediate field of \(\Omega/K\) and
\(d = [L:K]\). Let \(\pi\) be `InducedTorusShallow.baseUniformizer F`,
the uniformizer of \(F\) of additive value one.

- `irreducible_X_pow_sub_C_baseUniformizer` shows that \(X^d - \pi\) is
  irreducible over \(K\) for \(d > 0\). Over the valuation ring of \(K\)
  the polynomial is Eisenstein at the maximal ideal, which is generated
  by \(\pi\) (`maximalIdeal_eq_span_depthUniformizer`). Gauss's lemma,
  `Polynomial.Monic.irreducible_iff_irreducible_map_fraction_map`, then
  passes to \(K\).
- A private lemma constructs an integral element \(\varpi\) of \(L\)
  with \(d\cdot \nu(\varpi) = 1\). The residue field of \(K\) is
  algebraically closed, so the inertia degree of \(L/K\) is one, and
  `Ideal.sum_ramification_inertia_eq_finrank` makes the ramification
  index equal to \(d\). This is the argument of the private uniformizer
  lemma in `TameDegree`.

`isGalois_of_isTamelyRamified` proves that \(L/K\) is Galois when it is
tamely ramified (`IsTamelyRamifiedOverUnramifiedClosure`). By
`not_dvd_finrank_of_tame`, \(d\) is prime to the residue characteristic.

1. The quotient \(u = \pi/\varpi^d\) is a unit of the valuation ring of
   \(L\). `exists_principal_and_torsion` writes it as \(u = b\,t\), with
   \(b\) a principal unit and \(t\) a torsion unit of unit order \(m\).
2. Let \(c_1\) be the principal \(d\)-th root of \(b\) in \(\Omega\).
   For every \(\sigma \in \operatorname{Gal}(\Omega/L)\), \(\sigma c_1\)
   is again a principal \(d\)-th root of \(b\), because Galois
   automorphisms preserve \(v\)
   (`Kottwitz.CompositumUniformizer.sepClosureValuation_map`). Uniqueness
   gives \(\sigma c_1 = c_1\), and
   `InfiniteGalois.fixedField_fixingSubgroup` places \(c_1\) in \(L\).
3. Let \(c_2\) be any \(d\)-th root of \(t\) in \(\Omega\). It is a root
   of unity of order dividing \(dm\), so it lies in \(K\), and hence in
   \(L\).
4. The element \(\alpha = \varpi c_1 c_2\) of \(L\) satisfies
   \(\alpha^d = \pi\). Since \(X^d - \pi\) is irreducible of degree
   \(d = [L:K]\), it is the minimal polynomial of \(\alpha\) and
   \(K(\alpha) = L\).
5. \(K\) contains a primitive \(d\)-th root of unity. Mathlib's
   `isSplittingField_X_pow_sub_C_of_root_adjoin_eq_top` makes \(L\) the
   splitting field of \(X^d - \pi\), and
   `isGalois_of_isSplittingField_X_pow_sub_C` gives that \(L/K\) is
   Galois.

This is the classical description of tamely and totally ramified
extensions: they are generated by a root of a uniformizer.
Over \(K = F^{\mathrm{ur}}\) every finite extension is totally ramified
and the base contains the relevant roots of unity. The Galois property
is the hypothesis under which Kaletha–Prasad, *Bruhat–Tits Theory: A
New Approach* (2023), Appendix B.6, forms the norm of a weakly induced
torus \(T\) from a finite tame extension \(L/K\) for which \(T_L\) is
induced.

`isCyclic_of_isTamelyRamified` uses the same splitting field and primitive root
of unity. Mathlib's `isCyclic_of_isSplittingField_X_pow_sub_C` identifies the
Galois group with a cyclic group, as used in Kaletha–Prasad, Remark 12.8.4(1).
