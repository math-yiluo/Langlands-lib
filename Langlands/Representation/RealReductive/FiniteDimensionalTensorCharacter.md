# Regular characters and finite-dimensional tensor products

The finite-dimensional factor is written in an orthonormal basis. Its matrix action on a finite Hilbert sum of the first factor is the tensor representation. The integrated operator has an \((i,j)\)-block given by integrating the first representation against the test multiplied by the corresponding matrix entry. Each such block is trace class when this product is an allowed test. The sum of the block inclusions and projections is trace class, and cyclicity reduces its trace to the sum of the diagonal traces.

The Harish-Chandra space of the finite-dimensional factor is dense and closed, so its matrix entries are smooth. When the norm-one slice is the whole group and the central split Lie subspace vanishes, multiplying a test by a matrix entry preserves the test space. Integrating the finite sum of diagonal characters yields the regular character of the tensor representation. This is the tensor character identity used in Knapp, *Representation Theory of Semisimple Groups* (1986), §X.9, proof of Proposition 10.44 (b), equation (10.79), printed p. 380.

`contMDiff_trace_finiteDimensionalMatrix` gives smoothness of the trace by summing the smooth diagonal matrix entries.

Multiplication by a matrix entry preserves any support bound on the test. The result `hasTraceOn_tensorFiniteDimensional_of_tsupport_subset` therefore applies the tensor character calculation to a seed density valid on tests supported in a specified set. The regular character theorem uses this calculation on the whole group.
