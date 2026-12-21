# From compatible Picard kernels to the cameral defect

`CameralPicardDefectStatement` is a conditional form of the normalization
formula in Ngô, *Le lemme fondamental pour les algèbres de Lie*, §§4.9.1–4.9.4
(pp. 69–70). It separates the geometric comparison of Proposition 4.8.2(3)
from the calculation of dimensions via §§3.7–3.8. The relevant kernel is
the stack kernel, whose objects include a trivialization after extension
of the structure group.

Use the hypotheses of `CameralDiscriminantSumStatement` on the smooth,
quasi-compact, geometrically connected curve, the reduced root datum in
good characteristic, the toral twist, the finite étale presentation of
the outer torsor, the line bundle and the compatible Weyl action.
Specialize the parameter to a geometric point \(b\) of the generically
regular base. Let \(p\) denote the resulting section on the geometric
curve \(Y\) over \(\Omega\). For a given homomorphism \(j:J\to H\)
of commutative group schemes on \(Y\), the conclusion is
`HasGlobalDefect Y j (Δ Ω b)`, where \(\Delta\) is `cameralDelta`.
Thus a group representing the stack kernel exists with dimension
\(\Delta(\Omega,b)\).

## Geometric inputs

* `CameralPicardDiscs E p j` requires smooth affine groups and an
  isomorphism over the regular semisimple open of \(p\). At each
  remaining geometric point it gives a formal coordinate disc,
  a line frame and outer frame, and an arc satisfying the coordinate
  equation of `IsSectionArc`. On **that same disc**, the pullback of
  \(j\) must satisfy `IsCameralDiscMap`. The latter requires smooth
  affine models, a finite cameral algebra and a comparison from the
  source with the original fixed Weil functor which is generically
  invertible and satisfies `FixedWeil.TangentComparison`. It identifies
  the target with the normalized fixed Weil functor and requires equality
  of the given map with the induced normalization map. This is the
  local compatibility needed from the construction of the full
  regular centralizer and the finite type Néron model.
* `HasPicardDiscProduct X t j` is the product comparison on the same
  geometric curve, with structure map on the field given by \(t\).
  For smooth affine source and target it applies to any open over which
  \(j\) is invertible and any finite set indexing exactly the geometric
  points of its complement. If smooth affine commutative groups present
  the local kernels there, it gives a `PicardKernelRepresentation`
  for \(j\) and an isomorphism of its group with the product of those
  factors. `IsPicardDiscKernel` uses `Loop.KernelPresentation` for
  extension of framed torsors by the pulled-back homomorphism. It
  includes the group law and naturality on test algebras. The comparison
  contains no numerical dimension assumption.

The two inputs are hypotheses. The implication is formulated for
any \(j\) satisfying them and does not construct the global normalized
model or prove the gluing theorem. It gives the defect of the full stack
kernel. Relating this to the affine rank of an unframed Picard group
requires the separate scheme and stack kernel comparison of §4.9.3.
