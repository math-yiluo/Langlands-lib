# Descent of geometric root values

Waldspurger, *L'endoscopie tordue n'est pas si tordue, intégrales
orbitales*, May 2006 manuscript, §3.3, pp. 27–28, uses orbit norms
to describe root systems. For the transfer calculation, Mœglin and
Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
I.2.2, p. 30, specify the field by the root stabilizer. On pp. 32–33
they identify the indivisible restricted roots on the two sides and
give the explicit factors indexed by Galois orbits of those roots.
This module separates the descent of those evaluations from the descent
of a torus point. It uses the orbit representatives of `DiagramRootChart`.

For a root chart over \(K/F\), `NormInvariant` requires each norm
evaluation to be fixed by the Galois stabilizer of the corresponding
character. The input is a homomorphism from the diagram character
lattice to \(K^\times\).

For a chart over \(L/F\) and an extension \(K/L\), `RootValues`
specifies an element of the individual root field inside \(L\) for each
orbit representative. Its image in \(K\) must be the given evaluation.
Injectivity gives uniqueness of each value and preserves any common
power identity. `regular` uses `DiagramGroupRegular` over \(K\) and
root factors of the kinds prescribed by a dual parameter. Applying the
orbit test along the field embeddings gives regularity of each factor
over its own field, including both signs for multipliable roots.

Suppose \(K/F\) and \(L/F\) are Galois in a scalar tower and the torus
splits over \(L\). For the descended chart, `NormInvariant.exists_values`
and `NormInvariant.values` supply the root values. Indeed, extension of
characters intertwines Galois actions by restriction. The kernel fixes
the evaluation, placing it in \(L\) by Galois descent. Every element of
the character stabilizer over \(L\) lifts to a geometric automorphism
fixing the extended character, so the evaluation lies in the required
fixed field.

`RootValues.product` takes values of two homomorphisms whose geometric
evaluations differ by multiplication by the evaluation of a rational
point. The same product identity holds in each root field by scalar
extension of rational character values and injectivity.
