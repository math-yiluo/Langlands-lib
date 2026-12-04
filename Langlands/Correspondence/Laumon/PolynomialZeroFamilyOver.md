# Polynomial zero schemes over the ground field

Let \(k\) be a field. This module regards spectra of commutative
\(k\)-algebras, polynomial coordinate maps and their vanishing schemes as
objects and morphisms over \(\operatorname{Spec} k\). It also records the
cartesian squares used to specialize a polynomial family at rational
parameter values.

## Objects over the ground field

- `affineSchemeOver k R` is \(\operatorname{Spec} R\) with its structure map
  \(\operatorname{Spec} R \to \operatorname{Spec} k\), for a commutative
  \(k\)-algebra \(R\). It is quasi-compact and separated over \(k\), and of
  finite type when \(R\) is a finitely generated \(k\)-algebra. Write
  \(\mathbb{A}^1_k = \operatorname{Spec} k[X]\) and
  \(Z(F) = \operatorname{Spec} R[X]/(F)\) for \(F \in R[X]\).
- `polynomialLineOverIso` identifies \(\operatorname{Spec} k[X]\) over \(k\)
  with the affine-space line \(\mathbb{A}^1\) of weil-conjectures. By
  `polynomialLineOverIso_origin`, the rational point `polynomialPoint 0`,
  given by evaluation \(X \mapsto 0\), corresponds to the zero section.
  More generally, `polynomialPoint a` is the rational point given by
  evaluation at \(a \in k\).
- `polynomialZeroInclusionOver F` is the closed immersion
  \(Z(F) \to \operatorname{Spec} R[X]\). `polynomialMapOver F` is the map
  \(\operatorname{Spec} R[X] \to \mathbb{A}^1_k\) given by the \(k\)-algebra map
  \(k[X] \to R[X]\), \(X \mapsto F\). Both are morphisms over \(k\).
  `isPullback_polynomialZeroInclusionOver` shows that \(Z(F)\) is the fibre
  of `polynomialMapOver F` over the origin `polynomialPoint 0`.
- For a monic \(f \in k[X]\), `isProper_polynomialZeroOver_of_monic` shows
  that \(Z(f)\) is proper over \(k\), because it is finite over \(k\).

## The thick origin

Let \(m > 0\). `polynomialOriginReduction` is the rational point of
\(Z(X^m) = \operatorname{Spec} k[X]/(X^m)\) given by the residue map
\(k[X]/(X^m) \to k\). By `polynomialOriginReduction_comp_inclusion`, its
composite with the inclusion into \(\mathbb{A}^1_k\) is `polynomialPoint 0`.
By `polynomialOriginReduction_covers`, it is surjective on underlying spaces,
since \(Z(X^m)\) has one point.

`exists_isPullback_polynomialOriginReduction_of_etale` assumes that \(k\) is
algebraically closed. Let \(v : B \to Z(X^m)\) be a morphism over \(k\)
whose underlying morphism is étale, with \(B\) having exactly one point.
Then \(v\) is an isomorphism, by the stalk computation in the module
`ThickOriginLength`. Hence the rational point of \(Z(X^m)\) pulls back along
\(v\) to a rational point of \(B\) in a cartesian square.

## Rational fibres of a polynomial family

Let \(R\) be a commutative \(k\)-algebra, \(F \in R[X]\), and
\(a : R \to k\) a \(k\)-algebra map, giving the rational point
`affineAlgebraPoint a` of \(\operatorname{Spec} R\).

- `polynomialParameterProjection` and `polynomialLineProjection` are the two
  projections of \(\operatorname{Spec} R[X]\) to \(\operatorname{Spec} R\)
  and to \(\mathbb{A}^1_k\). `isPullback_polynomialParameterProjection` shows
  that they exhibit \(\operatorname{Spec} R[X]\) as the product over \(k\).
- `polynomialLineFibre a` maps \(\mathbb{A}^1_k\) into
  \(\operatorname{Spec} R[X]\) at the parameter \(a\).
  `isPullback_polynomialLineFibre` shows that it is the fibre over the
  rational point. By `polynomialLineFibre_comp_projection`, composing with
  `polynomialLineProjection` gives the identity.
- `polynomialFamilyProjection F` is the structure map \(Z(F) \to \operatorname{Spec} R\).
  `polynomialFamilyFibreInclusion a F` maps \(Z(a(F))\) into \(Z(F)\), where
  \(a(F)\) applies \(a\) to the coefficients. `isPullback_polynomialZeroFibre`
  and `polynomialFamilyFibreSquare` show that \(Z(a(F))\) is the fibre of
  \(Z(F)\) over \(a\), both inside the polynomial line and over the parameter
  scheme. `polynomialLineFibre_comp_polynomialMapOver` shows that restricting
  the coordinate map of \(F\) to the fibre gives the coordinate map of \(a(F)\).

These squares come from the affine pullback squares for base change of
polynomial rings and of the quotient \(R[X]/(F)\).

## Split fibres

For pairwise distinct \(a_1, \dots, a_m \in k\), let
\(f = \prod_i (X - a_i)\). `splitRootComponentOver` gives, for each \(i\), the
rational point of \(Z(f)\) at the root \(a_i\) as a morphism over \(k\).
Its underlying morphism is both an open immersion and a closed immersion. This is
because the Chinese remainder theorem identifies \(k[X]/(f)\) with
\(k^m\).
