# Occurrence of the bottom compact highest weight in a tensor

`tensorDualEvaluationEquiv` identifies \(V\otimes F\) with the linear maps \(F^*\to V\) for finite-dimensional \(F\). On a pure tensor \(v\otimes f\), the map sends \(\ell\) to \(\ell(f)v\). The dual action has the negative sign that makes evaluation compatible with the Lie actions. Currying an intertwiner \(W\otimes F^*\to V\) therefore gives an intertwiner \(W\to V\otimes F\).

`exists_dualHighestWeight_of_bottom` constructs a functional of highest weight \(-\eta_0\) that takes the value \(1\) on a given nonzero vector of bottom weight \(\eta_0\). The coordinate functional for that vector in a Cartan weight basis has this weight. Each positive root raises the value at the chamber element, so its action on the original module has zero bottom coordinate.

`compactCartanKHighestWeightSpace_tensor_ne_bot` assumes that an irreducible compact Lie algebra representation \(V\) has highest weight \(\nu-\eta_0\), that \(W\) has a nonzero highest vector of weight \(\nu\), and that the finite-dimensional compact tensor \(W\otimes F^*\) has invariant complements. The tensor of the highest vector in \(W\) with the dual bottom coordinate has weight \(\nu-\eta_0\). Its cyclic submodule has an irreducible quotient in which the generating vector survives. The complement yields an intertwining projection onto the cyclic submodule, and highest-weight uniqueness identifies its quotient with \(V\). Currying the resulting map sends the highest vector of \(W\) to a nonzero highest vector in \(V\otimes F\).

This is the tensor reciprocity argument for the compact tensor constituent used in Knapp, *Representation Theory of Semisimple Groups* (1986), pp. 462–464.
