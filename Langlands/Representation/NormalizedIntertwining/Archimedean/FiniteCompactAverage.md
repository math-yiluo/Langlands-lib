# Compact averages in admissible function models

`algebraicCompactAverage` integrates a weighted orbit in an algebraic
representation in which every orbit has finite linear span and continuous
scalar coefficients. The integral is characterized by integration against
every algebraic linear functional, using `FiniteSpanIntegral`.

Left invariance of Haar measure makes the weight-to-vector map intertwine
left translation of the weight with the representation action. For a weight
with finite left-translation span, this gives an intertwiner from its orbit
representation. Admissibility makes the space of these intertwiners finite
dimensional. `exists_finiteDimensional_algebraicCompactAverage` uses the
range of their evaluations to contain all averages with the given weight.
