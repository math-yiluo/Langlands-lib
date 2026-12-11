# Negative PBW words in a cyclic highest-weight module

`basisWordVector` evaluates a word in Lie algebra basis vectors in the enveloping action on a fixed vector. `basisWordVector_eigen` commutes a grading element across the letters of the word and adds their eigenvalues to the weight of the initial vector.

`cyclicLieSubmodule_eq_span_negativeWords` uses the ordered PBW spanning theorem. With the basis ordered by increasing grade, the suffix of nonnegative letters acts by a scalar on the highest line. The remaining words use only negative letters and span the cyclic submodule.

`finiteDimensional_of_cyclic_highestWeight_of_bounded` assumes a lower bound on the real parts of the grading eigenvalues in a cyclic module. The finitely many strictly negative grades give a uniform positive decrease per letter. Any word longer than the resulting length bound acts by zero, and the short words form a finite spanning set.
