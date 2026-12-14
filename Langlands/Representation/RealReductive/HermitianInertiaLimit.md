# Computing inertia by a diagonal limit

`SignedDiagonal` prescribes signs for the real diagonal of a matrix and requires its off-diagonal entries to vanish. A block with a single sign is definite after multiplication by that sign, since the quadratic expression becomes a sum of positive multiples of squared coordinate norms.

`eventually_inertia_diagonal` applies this observation to a family of vectors whose Gram entries converge along a filter. The number of vectors must equal the dimension of each space. Restricting to either sign, openness of `DefiniteGram` gives a definite subspace with dimension equal to the number of indices of that sign. The identity $a\varepsilon=2\mathbf{1}_{\varepsilon=a}-1$ for signs gives both dimension bounds for the sum of the limiting signs. No independence of the original vectors is assumed. The construction provides the limit step in the computation of weight space signatures.
