# Coroot parity under restriction along another coroot

For a normalized triple \(C\), `realCartanReflection` is the real-linear
map \(Y\mapsto Y-\operatorname{Re}\alpha(Y) H_C\) on the Cartan. It is
involutive because \(\operatorname{Re}\alpha(H_C)=2\). Precomposing by
it takes roots to roots by applying the complex adjoint action of
`reflectionRepresentative` to a nonzero root vector.

Let \(B,C\) be triples for roots of a theta-stable Cartan with each root
having zero real part on the other's coroot. Consider the set of roots
\(\gamma\) satisfying
\[
  \exp(\pi i\gamma(H_C))=-1,\qquad \gamma(H_B)\ne0.
\]
Assume every root in this set is nonzero on a fixed compact Cartan
vector \(X\). Then `eight_dvd_negativeCorootRoots_off_line` proves that
the cardinality of the set is divisible by eight. The proof successively
restricts to three positive half spaces, each time exhibiting an
involution exchanging the two halves.

1. Negation reverses the sign of \(\operatorname{Im}\gamma(X)\).
2. Reflection for \(B\) fixes \(X\) and \(H_C\) and reverses the sign of
   \(\operatorname{Re}\gamma(H_B)\).
3. Reflection for \(C\) fixes \(X\) and \(H_B\) and reverses the sign of
   \(\operatorname{Re}\gamma(H_C)\).

The exponential condition is preserved under negating its argument.
Compact and split root evaluations are respectively purely imaginary and
real, so all three sign tests have nonzero inputs.

If the split part of \(Q\) is the line of \(H_B\), the displayed set
is precisely the part of `C.negativeCorootRoots` omitted from the count
in `ncard_negativeCorootRoots_partialLevi`. The difference of the counts
is \(8k\), so division by four changes the exponent by \(2k\).
`corootParitySign_partialLeviTriple` therefore identifies the parity
scalars in the connected zero Levi and the ambient group.
