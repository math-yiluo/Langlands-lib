# A bounded matrix parameter for the real GL blocks

AGIKMS, *Local intertwining relations and co-tempered A-packets of classical
groups*, §2.5, p. 44 attaches individual parameters to the tempered
factors. The real GL parameter in `ArchimedeanGLFactorParameters` is
presented as a list of character and induced blocks. For compatibility
with the bounded matrix parameters of `Endoscopy.Parameter.LocalGL`, this
module constructs matrices for the actual Weil representation of that
list. It uses `LocalFactor.Archimedean.realModel` and the restriction
formulas in `Weil.ArchimedeanRepresentation`.

## Restriction to the complex Weil group

`HasUnitaryRestriction` requires a linear coordinate isomorphism and a
family of continuous unitary characters diagonalizing the restriction to
\(W_{\mathbb C}=\mathbb C^\times\). The proof for a `RealBlock` uses
`realBlockExponent b = 0`.

* For a real character the restricted action is multiplication by
  \(\chi(z\bar z)\). The sign factor has modulus one, and the modulus
  of the power of the positive absolute value is one because the real
  part of the exponent vanishes.
* For a character induced from \(\mathbb C^\times\), the two coordinates
  have characters \(\chi(z)\) and \(\chi(\bar z)\). Both have modulus
  one by `ComplexClassical.norm_character_of_exponent_re_zero`.

`HasUnitaryRestriction.sum` identifies the product of the two coordinate
spaces with functions on the disjoint union of the index sets. Induction
on the list, starting with the zero representation, gives
`hasUnitaryRestriction_realModel` under `IsBoundedReal`.

## Matrices and admissibility

`realWeilMatrix ds e` conjugates the entire `realModel ds` action by a
linear equivalence \(e\) to functions on `Fin n` and writes the resulting
operators as matrices. This includes the action of the element \(j\) of
\(W_{\mathbb R}\). The theorem `exists_realWeilMatrix_diagonal` uses
`realModel_rank` and the rank equality of the list to reindex the
diagonal coordinates by `Fin n`.

In these coordinates, semisimplicity and continuity on the complex Weil
group follow from `isSemisimple_diagGL` and `continuous_diagGL`.
`semisimpleOnWeil_of_complex` and `continuous_of_complex` extend the
results to the full real Weil group. The archimedean Deligne map is
trivial, so constant polynomials witness `AlgebraicL`.

`realWeilMatrix_conjugate` exhibits one change of basis valid for every
Weil element. In `boundedOnWeil_realWeilMatrix`, the diagonal matrices
lie in the compact set from `exists_compact_diagGL`. Its image under
conjugation is compact in GL. This bounds the restriction in **any**
basis, and `boundedOnWeil_of_complex` gives relative compactness on all
of \(W_{\mathbb R}\).

## Representation comparison

`IsRealMatrixParameter τ φ` asks for a list satisfying
`IsRealHilbertParameter τ ds` and `IsBoundedReal ds`, and coordinates
realizing the admissible parameter \(\varphi\) as `realWeilMatrix ds e`.
`exists_realMatrixParameter` builds such a parameter from the existence
of the bounded list. `IsRealMatrixParameter.tempered` deduces `TemperedL`
for every representative satisfying this relation. The passage from an
arbitrary tempered Hilbert representation to the input list is the
separate real GL assertion of `TemperedGLParameterStatement`.
