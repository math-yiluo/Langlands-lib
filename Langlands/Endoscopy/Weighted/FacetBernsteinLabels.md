# Product rules for Bruhat labels

The label of an element is the unique index furnished by the Bruhat decomposition. This module derives the inputs for the abstract argument of `FacetBernsteinCells` from that uniqueness and a real level representation of the Hecke generators.

In `exists_labels`, representatives with the same index give equal level elements and hence equal double cosets. Conversely replacing a point by another in its double coset preserves its index by uniqueness. The level element of a point is therefore the value of the operator family at its label.

`Labels.product_rules` maps the length additive and descent formulas to real level operators. In the increasing case the product is a single term. In the decreasing case the quadratic relation gives the two terms indexed by $ns$ and $n$. A descent by an involution $s$ writes $n=(ns)s$ with additive lengths. This gives the induction step for finiteness of right factors, as well as uniqueness of intermediate cosets for reduced products.
