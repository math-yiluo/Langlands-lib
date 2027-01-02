# Chamber geometry for extended Levi subgroups of the full even orthogonal group

## Source

- J. Arthur, *The endoscopic classification of representations: orthogonal and
  symplectic groups*, AMS Colloquium Publications 61 (2013), §2.3, p. 80: the set `P(M)`
  of parabolic subgroups with Levi component `M`, whose elements correspond to the
  chambers in `a_M`.
- Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and
  co-tempered A-packets of classical groups*, arXiv:2410.13504v3, §1.2, pp. 16–17: the
  parabolic and Levi subgroups of `O_{2n}`, obtained by extending the connected ones by
  `ε` when the connected parabolic is stable under it.

## Statement

`FullOrthogonalExtendedLeviChamberStatement.{u} : Prop` takes a proof `hf` of
`ClassicalTits.Even.FullParabolicStatement`, every prime `p`, every p-adic field `F`,
every `m : ℕ` and every `d ∈ Fˣ`. Put
`std s = fullParabolic hf F s` on all standard flags.

For each standard flag `s` satisfying `s.wing = none ∨ s.cuts.last = m` and each
`g ∈ O_{2m+2}(F)`, take `M = g (std s).M g⁻¹`. The assertion is
`ChamberDistance (parabolicsWithLevi std M) (chamberDistance std M)`.

Here `fullParabolic hf F s` is the standard parabolic decomposition `fullP s = fullM s ⋉
fullN s` of `ClassicalTits.Even.fullPoints m d`, the full isometry group `O_{2m+2}(F)`
(module `Langlands.Endoscopy.Classical.TitsEvenFull`). The condition on `s`
means that the Levi extends by the reflection `ε`. A wing at the last cut `m`
is erased by `stableFlag`. The definitions in `LeviChambers` still range over
the entire standard family when forming `P(M)` and counting the root Levi
subgroups `L ⊇ M` on which `Q.P ⊓ L` and `Q'.P ⊓ L` differ. `ChamberDistance`
in `SameLeviGallery` includes existence of a first step in a shortest gallery.

## Notes

- The proposition `FullParabolicStatement` is proved in the Library
  (`ClassicalTits.Even.fullParabolicStatement`, module
  `Langlands.Endoscopy.Classical.TitsEvenFullParabolicProof`). The fields `P`, `M`, `N`
  of `fullParabolic hf F s` do not depend on `hf`.
- `ClassicalChamberStatement` is the corresponding statement for the connected matrix
  models, among them `SO_{2m+2}` (`EvenOrthogonal.MatrixModel.standardParabolic`).
- This is a geometric input derived from the chamber description and the
  extension convention above. For extended Levis one expects the order and signs
  of the outer blocks to describe the chambers of the split centre. The root
  hyperplanes record changes of relative order and changes of sign. This file
  states the resulting distance property.
- `a_M` can be smaller than `a_{M°}`. For a flag without wing with a nonempty list of cuts ending at `m`,
  with `d` a square, `M° = GL_{n_1} × ⋯ × GL_{n_k} × SO_2` with split `SO_2 ≅ GL_1`.
  Then `M = M° ⋊ ⟨ε⟩` has `O_2` as middle factor, and `ε` inverts `SO_2`. So
  `dim a_M = k` while `dim a_{M°} = k + 1`, and `P(M)` in `O_{2m+2}` is not in bijection
  with `P(M°)` in `SO_{2m+2}`. The statement counts root Levi subgroups of the full group
  directly, so it covers this case.

## Why restrict the base flag?

Consider split `O₆` with a wing after the cut at `1`, giving `GL₁ × GL₂`.
Write `x,y` for the two block exponents. The two walls `x = y` and `x = -y`
separate `(x,y)` from `(-x,y)` for `x > y > 0`. In the connected chamber
description the intervening sector `|x| < y` puts the singleton last. In the
full group that order ends with a cut at `m = 2`. Erasing the wing leaves
`GL₂ × O₂`, which contains elements of determinant `-1` and cannot be a
conjugate of the original Levi. Thus the connected gallery argument cannot
simply identify the two sets of parabolics in this case. The present assertion
does not require a gallery for such a base flag.
