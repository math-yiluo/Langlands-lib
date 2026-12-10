# The Casimir action of a nondegenerate Killing form

Let \(L\) have a finite basis \(b_i\) and nondegenerate Killing
form, with Killing-dual basis \(c_i\). For a Lie representation
\(\rho\) by linear endomorphisms, `killingCasimirAction` is the
sum \(\sum_i\rho(b_i)\rho(c_i)\).

The matrices of \(\operatorname{ad}(x)\) in the two bases are
negative transposes by invariance of the Killing form. Expanding
the commutator with \(\rho(x)\) gives two finite double sums,
which cancel when their indices are interchanged.

In the adjoint representation, pairing the Casimir value at \(x\)
with \(y\) gives the trace of \(\operatorname{ad}(y)\operatorname{ad}(x)\)
in the basis \(c_i\). This is the Killing pairing of \(x\) and
\(y\). Nondegeneracy gives the identity action.
