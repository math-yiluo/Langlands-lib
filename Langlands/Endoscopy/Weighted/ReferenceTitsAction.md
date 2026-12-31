# From Weyl lifts to an absolute normalizer word

The absolute normalizers in the calculation of Mœglin–Waldspurger I.6.3 (13) involve an action on the full root datum and a possibly nontrivial action on coefficients. This module derives the section law and the length used in `DiagramReferenceGenerators` from simple lifts and Weyl products. The construction uses the based projection of `RootDatumEllipticDescent`.

Fix a finite reduced root datum with base \(b\). A group \(L\) acts through \(f:L\to\mathrm{Aut}(P)\). `TitsAction.Lifts` includes a homomorphism from the Weyl group to \(L\) projecting to its inclusion, and the following data in a group with \(L\)-action.

* A representative \(v(w)\) for each Weyl element, given by the product of the simple lifts along every reduced expression.
* Labels on roots in a commutative group mapping to the group of the lifts. Opposite roots have the same label. The simple lifts have the prescribed label squares and transport labels by reflection.
* On the simple lifts and images of the labels, the action of \(g\) is given by the based projection of \(f(g)\). Other elements can have a nontrivial action of the kernel of \(f\).

Write \(a=w(a)\sigma(a)\) with \(\sigma\) the based projection. `part` is \(w(a)\), and `part_mul` gives its cocycle law. `rep` takes \(g\) to \(v(w(f(g)))\). The label transport identity follows by induction along a reduced product. Opposition invariance then gives the identity on the selected positive roots.

The proof of `law` gives both classes of generators for `RootSigns.Section`. An element above a based automorphism has representative one and acts without inversions. A lift of a simple reflection has just one negative sign and the required square. For right multiplication by that lift the sign test gives positivity of the transformed simple root. The Coxeter length increases by one after applying the based permutation to the simple index, so appending that index gives a reduced expression and the required product. Every element factors as the lift of its Weyl part times an element above a based automorphism. This proves generation as a monoid, including the kernel of the action on roots.

`Lifts.word` takes a homomorphism into \(L\) and an equivariant homomorphism out of the group of lifts. It constructs the corresponding `AbsoluteWord`. The theorems `word_law` and `word_length` supply its section law and its inversion length. The latter uses `ReferenceTitsLength` with the chamber obtained from the same based projection. Projection to the common diagram and identification of the projected labels are separate conditions.
