# Splitting before centralizer descent

`WeightSplitDescent` and `WeightFaceIntegral` combine two operations in the weight calculation of Waldspurger, *Endoscopie et changement de caractéristique, intégrales orbitales pondérées*, §§6.8–6.9, pp. 1804–1807. In a common Euclidean space the relative roots of a subgroup can be projections to a smaller split apartment. The following variant separates splitting from descent so the two relative root systems can be used independently.

## The ambient factor

For an ambient face \(Q\) and a centralizer point \(g'\), `CentralizerChambers.restrictedWeight` is the weight for the Levi roots of \(Q\) with heights
\[
S\longmapsto H^{\mathrm{res}}_{Q\cup S}(g').
\]
Here the height on an ambient chamber is obtained from its partner by restricting characters. This factor is the value at zero of the restricted family in the splitting formula, before applying §6.8 (12).

Assume positivity of both sets of negative heights on the ambient arrangement. Subtracting them gives an orthogonal family of differences. `weight_vertex_eq_sum_restrictedWeight` applies the hull formula and `twistedWeight_add_of_splitting` under `SplittingAtZeroStatement`. This gives the sum of the restricted weights times the splitting functions at the face heights of the differences. `integral_weight_vertex_eq_sum_restrictedWeight` integrates this equality on a compact open set by integrability of the face functions and linearity for finite sums. These results only impose root system and Levi space conditions on the ambient arrangement.

## Simultaneous faces

Let \(b\leq a\) be the two Levi spaces and \(q\in b\). Use the faces of both systems selected by this same point. `HeightsUnder.simultaneous_face` carries the projection identity for heights to these two faces. For a direction \(h\) regular for the ambient Levi roots, perturb \(q\) to \(q+th\) for a sufficiently small \(t>0\). Apply the sign preservation lemma to the **union** of the two finite root sets. In each system the roots nonzero at \(q\) keep their signs and the vanishing roots acquire the signs at \(h\). This proves the required chamber containment and allows use of the original projection identity.

`HeightsUnder.descent_on_face` applies `twistedWeight_eq_sum_descent` with the resulting heights and the two positive orthogonal families restricted to the faces. It needs the inclusion of the two central spaces for the Levi roots and a transverse offset. It does not assume containment of the two finite root sets.
