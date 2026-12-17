# Weighted cardinality and fixed objects in dependent products

`Langlands.GroupoidCardinality.piStatement` proves both clauses of
[`PiStatement`](GroupoidPi.md). The counting argument extends the
[formula for two factors](GroupoidCardinality/Basic.md) by choosing
representatives simultaneously in all coordinates.

## Counting classes and automorphisms

For a tuple of isomorphism classes \(s=(s_i)\), let \(x(s)_i\) be the
representative chosen by `fromSkeleton` for \(s_i\). The map
\(s\mapsto [x(s)]\) is bijective by `pi_classes`. Indeed, `Pi.isoApp`
projects an isomorphism of two such tuples to each coordinate, proving
equality of their class labels. Given a representative \(y\) of any class
in the product, take \(s_i=[y_i]\). Then `Pi.isoMk` assembles the
isomorphisms \(x(s)_i\cong y_i\) into an isomorphism \(x(s)\cong y\).

For a finite index type and finite groupoids, `IsFinite.pi` now gives
finiteness of the product. Its set of classes is the image of the finite
product of the sets of classes. Every arrow is invertible by
`isIso_pi_iff`, and the endomorphisms of a tuple are precisely tuples of
endomorphisms, so each automorphism group is finite.

In `weightedCard_pi`, `weightedCard_eq_sum` computes the sum on the
product using the representatives \(x(s)\). On the other side,
`Fintype.prod_sum` expands the product of the individual sums over the
same tuples \(s\). For \(x=x(s)\), the summands agree because
\[
  \frac{\prod_i a_i(x_i)}{|\operatorname{Aut}(x)|}
  = \frac{\prod_i a_i(x_i)}{\prod_i |\operatorname{Aut}(x_i)|}
  = \prod_i \frac{a_i(x_i)}{|\operatorname{Aut}(x_i)|}.
\]
The first equality uses `Nat.card_pi` and `Nat.cast_prod`. The second
uses `Finset.prod_div_distrib`, which also holds when an order maps to
zero in the field, with Lean's convention for division by zero. For an
empty index type the unique tuple has one automorphism and weight one,
so the sum agrees with the empty product.

## The projection on fixed objects

`fixedPi_isEquivalence` works for any index type and arbitrary categories.
Write the structure of a fixed object \(X\) as a tuple of isomorphisms
\(\phi_i:F_i(X_i)\cong X_i\). Projection by `fixedPi` uses
`IsoAlgebra.mapOfNatIso` with the identity comparison, so its structure
arrow in coordinate \(i\) is the composite of an identity with \(\phi_i\).

* **Faithfulness.** Equality after projection gives equality of each
  underlying arrow. Function extensionality, `Algebra.Hom.ext` and
  `ObjectProperty.hom_ext` give equality of the original morphisms.
* **Fullness.** Given coordinate morphisms from the projections of \(X\)
  to those of \(Y\), assemble their underlying arrows \(k_i\) into a
  tuple. Removing the two identity composites from each compatibility
  equation gives \(\psi_i\circ F_i(k_i)=k_i\circ\phi_i\), where
  \(\psi_i\) is the structure of \(Y\) in coordinate \(i\). These
  equations prove compatibility in the product. The resulting morphism
  projects to the given family.
* **Surjectivity on objects.** Assemble the carriers of the given family
  and combine its structure isomorphisms with `Pi.isoMk`. After removing
  the identity composite, each projection equals the given fixed object.
  This implies essential surjectivity by `Functor.essSurj_of_surj`.
