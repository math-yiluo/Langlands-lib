# Extension from the neutral centralizer on the pointed base

`PointedPicardExtensionStatement` identifies the projection between the
quotients in `PointedPicardSheavesStatement` by its action on torsors.
This is a relative compatibility underlying Ngô, *Le lemme fondamental
pour les algèbres de Lie*, §5.5, pp. 98–99. Its geometric inputs are
motivated by Lemma 4.10.2 and Proposition 4.10.3, pp. 71–72.

Take a smooth separated curve over a field, a family of parameters,
a rational mark and a frame there in an étale cover. Use the pointed
base of toral lifts at the mark on the regular locus, over which the
toral map is étale. Let \(i:J'\to J\) exhibit the relative identity
component of a smooth affine commutative group over the coefficient
space, with \(J'\) smooth. Use `PicardModel` for both groups, including
their rigidified representations, regular torus charts and geometric
modification formulas for the same root datum. `CompatibleTorusCharts`
requires that on every regularly framed test, evaluating a point after
applying \(i\) gives the same character values as evaluating it before.

Assume a frontier stratification with monotone pairs \((I,W)\) of
subgroups of a finite group acting on the finite free cocharacter
lattice. Assume the two geometric maps \(q'_t,q_t\) from this lattice
are surjective. Over an algebraically closed field of characteristic
zero the characters factoring through \(q'_t\) must be exactly the
\(W\)-fixed characters. For \(q_t\) impose in addition
\(I\subseteq W_0(\kappa)\) for the specified subgroup attached to a
character \(\kappa\).

There is a unique family of homomorphisms \(f_t\) on geometric Picard
component groups satisfying `IsPicardExtensionMap`. On each geometric
test curve every \(J'\)-torsor admits a \(J\)-torsor with an equivariant
map along the specialized \(i\), and every such map carries the source
class to the target class under \(f_t\). The formula
\(f_t(q'_t(\nu))=q_t(\nu)\) holds for all cocharacters.

A unique morphism of the two étale quotient sheaves realizes these
homomorphisms. In `RealizesMap`, stalk identifications respect the
labels and identify sections on each étale test with the component
assignments given locally by torsor families. The morphism acts by
\(f_t\) on the stalks and on all values of those assignments. Equivalently
it is an epimorphism commuting with the two lattice projections.
