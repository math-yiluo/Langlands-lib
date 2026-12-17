# Rational coefficients from ordinary symmetric derivatives

`SymmetricBlocks.Classes E n` is the finite-length Grothendieck group
for $\mathrm{GL}_n(E)$ with complex representations. `ordinaryPower`
iterates the symmetric Jacquet derivative on these groups over the
integers. Its order zero and successor formulas are the corresponding
rules for `GradedDerivative.power`.

Fix a positive block size $d$, an admissible irreducible outside test,
the continuous field involution and a Haar measure in every rank.
Suppose an ordinary class $c$ bounds a finite twisted character $x$ in
rank $n$ in the sense of `TwistedExtension.TraceBound`. Write $b$ for
the ordinary power of order $k$ in rank $m$ and $y$ for the component
of the divided twisted derivative of $x$ in this rank.

* `higherDerivative_bound` proves that $b$ bounds $k!y$. Apply
  `GradedDerivative.power_relation` to `TraceBound` using
  `characterDerivative_bound` for one step.
* `higherDerivative_of_length_zero` gives $y=0$ when the ordinary length
  of $b$ is zero, by cancellation of the nonzero factorial.
* `higherDerivative_scalar` supposes that one admissible irreducible has
  multiplicity in $b$ equal to the whole length $l$. For any chosen
  involutive extension of it, $y$ is $z/k!$ times the corresponding
  character for some integer $z$ with $|z|\le l$. Apply
  `TraceBound.scalar` and divide the resulting equality by $k!$.

This derives the rational scalar step used before Lemma C.3.1 in
Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, arXiv:2410.13504v3, Appendix
C.2–C.3, conditional on the ordinary support calculation. No binary or
nonvanishing assertion about the coefficient is used or deduced here.
