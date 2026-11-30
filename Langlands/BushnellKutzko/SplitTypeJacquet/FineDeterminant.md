# Determinants in the fine and maximal reductions

Module `Langlands.BushnellKutzko.SplitTypeJacquet.FineDeterminant`. Notation as in
`MaximalJQuotient` and `FineParabolicQuotient`.

- `maximalJReduction_det`: let `x` be an `E`-linear automorphism whose restriction of scalars
  lies in `U(𝔅_M)`. There is a unit `a` of `subfieldIntegers F E` equal to `det_E x` in `E`, and
  the determinant of `maximalJReduction` at `x` is the image of the residue of `a` under
  `residueEquivE φ`. The coordinate matrix of `x` preserves the zeroth lattice, so
  `maximalReduction_det` gives its determinant as an integral unit of `𝒪[E]` whose residue is the
  determinant of the reduction; `φ` transports the unit and its residue.
- `fineDeterminant : U(𝔅) U¹(𝔄) →* 𝓀[E]ˣ` is the determinant of the block diagonal matrix of
  `fineLeviReduction`. `fineDeterminant_apply_congruence`: it is trivial on `U¹(𝔄)`.
- `fineDeterminant_comp_fineParabolic`: if `U¹(𝔄_M) ≤ U¹(𝔄)`, then on `P = U(𝔅) J¹(β, 𝔄_M)` the
  fine determinant is the determinant of `maximalJReduction`. By
  `fineLeviReduction_comp_fineParabolic` the fine Levi reduction on `P` is the Levi projection of
  an element of the finite parabolic, and a block triangular matrix has the determinant of its
  block diagonal part (`determinant_blockParabolic`).

These identities compare characters of the form `χ ∘ det` on the two groups. Such characters
are the twists relating `β`-extensions in C. J. Bushnell and P. C. Kutzko, *The admissible dual
of GL(N) via compact open subgroups* (1993), (5.2.2)(ii), printed p. 166 (PDF p. 178). The
statements here are derived from the matrix description of the reductions.
