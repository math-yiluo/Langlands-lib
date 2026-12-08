# Local Jacquet character comparison for a scalar twist

`kappaJacquetEnd` descends a scalar-twist intertwiner \(A\) to the actual
coinvariants by \(N\) when the twisting character is trivial on \(N\).
`kappaJacquetEnd_covariance` proves that the induced endomorphism has the
restricted twisting character on the normalizing subgroup \(M\).

`kappaJacquetLocalCharacter` proves `KappaJacquetLocalCharacterStatement`.
It compares two given local values for the twisted distributions at an
element \(m\) of \(M\) in the kernel of the character. It assumes
admissibility of the ambient representation and the unnormalized Jacquet
representation, closedness of \(M\), an open character kernel, and
arbitrarily small compact open subgroups with the Iwahori contraction for
\(m\). The determinant character is trivial on the unipotent radical in
the general linear application.

The proof chooses a compact open subgroup \(K\) inside the character
kernel so that \(mK\) and \(m(K\cap M)\) lie in the two local value
neighborhoods. Evaluating each distribution on the corresponding
translated mass-one indicator gives the trace of the compressed action
times the restriction of the intertwiner. On the ambient fixed vectors this
restriction commutes with compression, by commutation at \(m\) and
naturality of compact averaging. The fixed-vector quotient map intertwines
the restricted operators and descends the compressed action at \(m\).
`trace_compressedAction_mul_of_iwahoriContraction` then identifies the two
finite-dimensional traces.

The comparison is the scalar-twist analogue of the Casselman character
relation used by Clozel in *The fundamental lemma for stable base change*,
§2.1, proof of Proposition 2.1, p. 261. It uses the character covariance
convention of Henniart–Herb, *Automorphic induction for GL(n) (over local
non-archimedean fields)*, §3.9, p. 143.
