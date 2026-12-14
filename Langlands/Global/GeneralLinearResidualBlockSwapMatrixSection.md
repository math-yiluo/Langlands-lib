# The centred local section of a twisted cuspidal pair

`blockSwapLocalCardinality` is the residue cardinality $q$ of the completion at $v$, viewed as a real number. For blocks of sizes $m=r+1$ and $n=t+1$, `levFactor_twoBlockLine` identifies the scalar at a local Levi element $(a,d)$ with

$$
  \delta_P(a,d)^{1/2}
  |\det a|_v^{s n/(m+n)} |\det d|_v^{-s m/(m+n)}.
$$

In Lean the last factors are unramified characters given by their uniformizer values. The proof uses the formula $|x|_v=q^{-\operatorname{ord}_v(x)}$ to express each character as an exponential. Expanding the single ordered pair in the Levi modulus gives $\delta_P=|\det a|_v^n/|\det d|_v^m$. Its logarithm gives exactly the sum of the two exponents in the exponential, by the definition of `twoBlockDirection`.

`isTwoBlockLineSection_twisted` applies this calculation to a spherical cuspidal pair at an adele trivial at $v$. It assumes that $v$ avoids the exceptional sets of the section and the spectral presentations of the first and dual second realizations, that the two local components are irreducible and admissible, and that the two tuples represent the respective spectra. It proves `IsTwoBlockLineSection` for every complex $s$. Compact invariance follows from the section and height invariances, the parabolic formula from `exists_blockSwapLocalCoefficient` and the scalar calculation above, and the two Hecke equations from `blockSwapLocalCoefficient_hecke`.
