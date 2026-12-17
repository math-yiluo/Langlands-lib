# Products of weighted groupoids and their fixed objects

For a finite index type \(I\), let \(C_i\) be categories. The dependent
product category has tuples of objects and coordinatewise arrows.
For weights \(a_i\) with values in a commutative monoid, `Weight.pi`
assigns \(\prod_i a_i(x_i)\) to \(x\). Invariance follows by applying
invariance in each coordinate.

`PiStatement` gives two facts used when separating independent factors
in Ngô, *Le lemme fondamental pour les algèbres de Lie*, §§8.4.2–4,
pp. 154–155, with the weighted cardinality of §8.1.3, p. 137.

* If each \(C_i\) is a groupoid with finitely many isomorphism classes
  and finite automorphism groups, the product has the same finiteness
  properties. For weights over a field,
  \[
  \sum_{[x]}\frac{\prod_i a_i(x_i)}{|\operatorname{Aut}(x)|}
    = \prod_i\left(\sum_{[y]\in\pi_0 C_i}
         \frac{a_i(y)}{|\operatorname{Aut}(y)|}\right).
  \]
  A tuple of representatives represents a product class uniquely, and
  its automorphism order is the product of the individual orders. This
  gives the formula by distributivity. Both sides are one for empty
  \(I\). As in `weightedCard`, division uses the field operations of
  Lean, including division by zero in positive characteristic.
* For any endofunctors \(F_i\) of the categories, `fixedPi` projects a
  fixed object of the product functor to its fixed objects in the
  factors. It is an equivalence, since both the structure isomorphisms
  and the morphism equations are coordinatewise. This clause needs no
  groupoid or finiteness assumption on the categories themselves.
