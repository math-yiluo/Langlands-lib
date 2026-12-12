# Coordinate weights of the Witt structure polynomials

`WittCovector.coordinateWeight` weights coordinate \(i\) of
an input by \(p^i\) times the weight of the input. Each
coordinate polynomial for Witt addition and negation has
weight \(p^i\) when the inputs have weight one. For
multiplication the same identity holds for the weight of
each input separately.

The ghost polynomial in a single input is homogeneous of
the corresponding weight. The rational Witt recurrence
then gives the weight of every output coordinate by
induction. Injectivity of the coefficient inclusion into
\(\mathbb Q\) transfers the result to the integral
structure polynomials.

These weights control nilpotent-tail stabilization of
the Witt covector operations. See Fontaine, *Groupes
p-divisibles sur les corps locaux*, Chapter II, §§1.4–1.6,
pp. 73–80. [Fontaine](https://numdam.org/item/AST_1977__47-48__1_0/)
