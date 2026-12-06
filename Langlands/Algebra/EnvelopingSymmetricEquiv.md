# The linear symmetrization equivalence

`symmetricAlgebraEnvelopingEquiv` identifies the symmetric algebra and the
universal enveloping algebra as vector spaces for a finite-dimensional Lie
algebra over a field of characteristic zero. Its forward map is the normalized
symmetrization from `SymmetricAlgebraEnvelopingSymmetrization`.

The proof uses the PBW symbol on each filtered piece. A word of length \(d\)
and its normalized permutation average have the same degree-\(d\) symbol. For
an arbitrary element of symmetric degree at most \(d\), linearity identifies
this symbol with the basis polynomial of its homogeneous component of degree
\(d\). If its symmetrization vanishes, that component must vanish. Induction
down the degree filtration proves injectivity. Surjectivity is the filtered
surjectivity theorem for normalized symmetrization.
