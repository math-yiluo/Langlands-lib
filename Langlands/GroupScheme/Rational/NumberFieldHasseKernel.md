# The number-field Hasse kernel on torsor classes

For a smooth affine algebraic group `G` over a number field `F`,
`NumberFieldHasseKernel F G` models `ker¹(F,G)` as a pointed set of
torsor classes. It uses `Cocycle G U` on the actual cover
`U = Spec F̄ → Spec F`, restricts to `Cocycle.LocallyTrivial`, and
quotients by `Cocycle.Cohomologous`. The local predicate uses every
finite and infinite completion of `F`. At each place the cocycle
becomes a coboundary on the pulled-back cover. This describes the
triviality of the corresponding torsor over the completion by
faithfully flat descent. For smooth affine groups, flat torsor
cohomology agrees with Galois `H¹`, and every torsor is trivialized
by the algebraic-closure cover.

The distinguished class `NumberFieldHasseKernel.trivial` is represented
by the coboundary of the unit. The theorem `mk_eq_trivial_iff`
identifies that class by the coboundary equation. A cochain relating a
cocycle to the unit gives a trivializing cochain by inversion.
Conversely, two coboundaries define the same class. The map
`NumberFieldHasseKernel.map f` for a group-scheme homomorphism `f`
postcomposes the cocycle with `f`. Pullback of the base commutes with
this map on cocycle values, so a trivializing cochain at a completion
maps to a trivializing cochain at that completion. The map preserves
cohomology equivalence and the distinguished class. The proof uses
`Cocycle.IsTrivial.map` and `Cocycle.LocallyTrivial.map`.

`NumberFieldHasseKernel.Relative f` is the fibre of this map over the
distinguished class. For the inclusion `I₀ = G_{γ₀} → G` over `ℚ`,
its cardinality is Kottwitz's factor `c₂(γ₀)` in (3.1). The copy
factor of (19.5) is the cardinality of `NumberFieldHasseKernel ℚ G`.
Finiteness and the evaluation of these cardinalities require the
arithmetic of the specified groups.

## Sources

- J. S. Milne, *Algebraic Groups* (2017), Proposition 3.50 and the following
  paragraph, printed p. 80 (PDF p. 96),
  gives the correspondence between Galois `H¹` and torsors for smooth
  groups and the interpretation as flat cohomology.
  `milne-2017-algebraic-groups`,
  SHA-256 `899b0f44f3c3ccfbaf5ed1cf9c180be7a8016b1c0e9709ca0c206304e5bd1cd0`.
- R. E. Kottwitz, *Shimura Varieties and λ-adic Representations* (1990),
  §3, printed p. 172, defines the fibre whose cardinality is `c₂(γ₀)`.
  `kottwitz-1990-shimura-varieties-lambda-adic-representations`,
  SHA-256 `f64cd2fe4e3e71b844e9787e12cef417d7df2b3417369fbe2c2ce8a50cc262e7`.
- R. E. Kottwitz, *Points on Some Shimura Varieties over Finite Fields*
  (1992), pp. 441–442, (19.4)–(19.6), gives the factors from `ker¹`
  for one copy and for the full moduli scheme.
  `kottwitz-1992-points-shimura-finite-fields`,
  SHA-256 `c7cede3d0a5e201068e6100acbb3832adb67767d69248ec65458e7cc74ee46f1`.
