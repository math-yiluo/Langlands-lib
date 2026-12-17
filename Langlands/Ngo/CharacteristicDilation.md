# Dilation of the Lie characteristic map

For the split pinned group in good characteristic, let $\chi$ be the
characteristic map obtained by Chevalley restriction. Equip the Lie
algebra with the action of the multiplicative group given by scalar
multiplication on affine tests. Equip the toral quotient with the action
induced by scalar multiplication on the torus Lie algebra.

`CharacteristicDilationStatement` says that for a point $x$ of the Lie
algebra and a unit $t$ over any test scheme over the field,
$\chi(t x)=t\cdot\chi(x)$. The statement allows any realizations of the
actions satisfying `Lie.RepresentsDilation` and `ToralDilation`.

This is the compatibility of the quotient map in Ngô, *Le lemme fondamental
pour les algèbres de Lie*, §§1.1 and 2.2.3. It isolates the input for lifting
the action to the regular centralizer. No equivariance of a Kostant section
is assumed.
