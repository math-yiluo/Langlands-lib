# Coverage of regular stable sums by products of ordinary classes

This is an internal construction for the product of place sets in
J. Arthur, *A stable trace formula I. General expansions*, §2,
pp. 30–32, applied to the regular stable orbital sums of §1,
pp. 18–21. Write \(V\subseteq S\), with \(V\) containing all infinite
places, and \(W=S\setminus V\). The unbounded classes at \(W\) enter
because a regular stable sum at \(S\) can involve them even though
the coefficient expansion uses bounded classes at \(W\).

* `RegularModTorus.stabilizer` proves that a central element translating
  a regular point to a conjugate is one. At each place, pull the
  conjugacy to the algebraic closure. Regularity in the quotient forces
  the geometric central element to be one. The base change map is an
  epimorphism by faithful flatness, so this equality descends.
  `exists_class` uses the point itself as its semisimple part to give
  an ordinary orbital class whenever the point is in the height domain.
* `HeightMaps` requires linear maps on the real height spaces modulo the
  central directions between each pair of global components. On tuples
  giving the same point over \(W\), the map must identify the projected
  heights at each place in \(W\). `single` supplies identity maps when
  the global index is a subsingleton. `central` supplies zero maps when
  all the central height images are the whole height spaces.
* `all_lifts` sums the local relations. Hence zero projected height
  for one global lift implies zero for every lift. `added` first takes
  the lift determined by the component at \(S\). If the full point and
  its original restriction are in their respective height domains, the
  product formula for heights and subgroup cancellation give the
  required vanishing for this lift.
* `covers_regular` starts with a point of an orbit in a regular stable
  class at \(S\) whose restriction to \(V\) is in the original height
  domain. The full point lies in the height domain since the central
  elements and conjugators in the orbit description lie there.
  Regularity restricts to both factors. It gives the ordinary class
  at \(V\) and a semisimple representative at \(W\) to which `added`
  applies. The point thus belongs to the product of the two classes.

`regularProducts` combines coverage with the embedding `pairSemisimple`.
It assumes the height comparison maps and the factorization on unbounded
added classes, with a scalar common to the original classes in a fixed
regular stable fibre for a fixed added test. Existence of the maps in
general and this integral normalization are separate inputs.
