# The number-field Hasse kernel in type \(E_7\)

`Langlands.GroupScheme.numberFieldTypeE7Hasse` proves `NumberFieldTypeE7HasseStatement.{u}`
from [NumberFieldHasseKernelTypeReduction](NumberFieldHasseKernelTypeReduction.md). Let
\(F\) be a number field and \(G\) an affine, locally finite-type, simply connected,
absolutely almost-simple group scheme over \(F\). The actual Tits index data on \(G\)
come with a bijection of the simple vertices with `Fin 7` that identifies the Cartan
pairings with `CartanMatrix.E 7`. For every finite Galois extension \(L/F\), a cocycle
of \(G\) on \(\operatorname{Spec} L\to\operatorname{Spec} F\) is trivial if it is
trivial on the full pullback of the cover to each completion of \(F\), including the
archimedean ones. The fields and schemes are in the arbitrary universe `u`.

## Proof

`numberFieldTypeE7Hasse_of_inputs` uses the three propositions in
[NumberFieldTypeE7HasseInputs](NumberFieldTypeE7HasseInputs.md).

1. The quadratic splitting field proposition gives a totally complex intermediate
   field \(E\) of the separable closure of \(F\) with \([E:F]=2\) and \(G_E\)
   quasi-split. The extension is Galois since it is separable and quadratic. The proof
   obtains a common finite Galois extension \(M/F\) of \(L/F\) and \(E/F\) using
   `TypeE6HasseReduction.exists_common_galois`, and equips it with the scalar towers
   through \(L\) and \(E\) using the given embeddings. Then \(M/E\) is finite Galois.
2. Pullback preserves affineness and local finite type. The proof transports simple
   connectedness and absolute almost-simplicity to \(G_E\). It uses
   `TypeE6HasseReduction.closureEquiv` and `TitsIndexData.separableScalarExtension` to
   base-change the index data. The equivalence of simple vertices preserves the Cartan
   pairings, so the numbering gives type \(E_7\) for \(G_E\). The totally complex
   vanishing proposition makes the scalar extension of the cocycle to the cover
   \(M/E\) trivial. `GaloisCocycle.isTrivial_baseChange_of_scalarExtension` reflects
   that triviality to the full pullback cover over \(E\).
3. `Cocycle.isTrivial_of_baseChange_isTrivial_of_kernel` applies inflation–restriction
   to the common field \(M\). It uses local triviality over \(F\), the triviality over
   \(E\) from step 2, and the quadratic Hasse kernel proposition for \(E/F\). It
   concludes triviality on the original cover \(L/F\).

The final theorem uses `numberFieldTotallyComplexTypeE7` for vanishing over totally
complex fields, `numberFieldTypeE7QuadraticSplittingField` for the quadratic extension,
and `numberFieldTypeE7QuadraticHasse` for the kernel on that cover.

The assembly follows the number-field argument of V. Platonov and A. Rapinchuk,
*Algebraic Groups and Number Theory* (Academic Press, 1994), §6.8, printed p. 386
(PDF p. 396). The source chooses a totally imaginary quadratic extension over which
the group splits and the cocycle class vanishes. Inflation–restriction then reduces
the Hasse kernel to that quadratic cover.
