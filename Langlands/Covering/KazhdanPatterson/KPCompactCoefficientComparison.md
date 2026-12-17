# Detection of individual primary coefficients on compact sets

This is an alternative rational class calculation for Mezo, *Comparisons of general linear groups and their metaplectic coverings II*, Theorem A(ii), p. 571. It uses interpolation on all rational power classes in the one-block group. The threshold in the resulting coefficient identity can depend on the rational element. The argument needs no smaller-centralizer coefficient comparison once the equality of the two full-group sums is available.

`CoefficientDescent.eq_of_powerIsolation` is the algebraic step for an ordered Levi with $k$ blocks. Suppose the common class function $F$ is supported on power classes and isolates the class of $x^n$, where $x$ is primary on each block. Suppose also that

$$\sum_t a(t) F(t^n)=n^k \sum_t b(t) F(t).$$

Only a finite fibre contributes to the left. The primary support of $a$ allows the sum on this fibre to be taken over independent translations of the blocks of $x$ by $n$th roots of unity. The ordinary coefficient is invariant under these translations by descent. This produces $n^k a([x])F([x^n])$, and cancellation gives $a([x])=b([x^n])$.

For a single block, `eventualComparison_of_orbitalEquality` uses a nonzero quotient measure at each rational power class with orbit pushforward finite on compacts. For each fixed smooth anti-genuine cover test it assumes the class sum identity for all sufficiently large sets of places with the outside unit, with $F$ supported on powers and vanishing there exactly when the corresponding orbital integral vanishes. Smooth orbital interpolation produces a test isolating the class of any given power against all other rational powers. This test eventually factors with the outside unit. The algebraic calculation then applies whenever the coefficient descent data are also available.

`EventualComparison.on_finite` makes the threshold uniform on a finite set of rational classes by choosing one primary representative when there is one. `on_compact` applies this to all classes whose powers have ambient characteristic polynomials occurring on a fixed compact adelic set. Finiteness follows from compact class finiteness and finiteness of the fibres of powering.
