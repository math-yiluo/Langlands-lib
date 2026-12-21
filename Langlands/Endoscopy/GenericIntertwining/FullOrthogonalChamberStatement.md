# The chamber geometry of the parabolic subgroups of the full even orthogonal group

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

`FullOrthogonalChamberStatement.{u} : Prop` asserts: for every proof `hf` of
`ClassicalTits.Even.FullParabolicStatement`, every prime `p`, every p-adic field `F`,
every `m : ℕ` and every `d ∈ Fˣ`,

`ChamberGeometry (fun s : EvenOrthogonal.StandardFlag m d => fullParabolic hf F s)`.

Here `fullParabolic hf F s` is the standard parabolic decomposition `fullP s = fullM s ⋉
fullN s` of `ClassicalTits.Even.fullPoints m d`, the full isometry group `O_{2m+2}(F)`
(module `Langlands.Endoscopy.Classical.TitsEvenFull`). `ChamberGeometry` (module
`Langlands.Endoscopy.GenericIntertwining.LeviChambers`) says that for every conjugate `M`
of a standard Levi subgroup, `chamberDistance std M` is a `ChamberDistance` on
`parabolicsWithLevi std M` (module `Langlands.Endoscopy.GenericIntertwining.SameLeviGallery`).
The distance counts the root Levi subgroups `L ⊇ M` on which `Q.P ⊓ L` and `Q'.P ⊓ L`
differ.

## Notes

- The proposition `FullParabolicStatement` is proved in the Library
  (`ClassicalTits.Even.fullParabolicStatement`, module
  `Langlands.Endoscopy.Classical.TitsEvenFullParabolicProof`). The fields `P`, `M`, `N`
  of `fullParabolic hf F s` do not depend on `hf`.
- `ClassicalChamberStatement` is the corresponding statement for the connected matrix
  models, among them `SO_{2m+2}` (`EvenOrthogonal.MatrixModel.standardParabolic`).
- Why the statement is expected. As for connected groups, the parabolic subgroups of
  `O_{2m+2}` with Levi subgroup `M` correspond to the chambers of `a_M` cut out by the
  roots of the split centre `A_M`. The root Levi subgroups containing `M` are the
  centralizers in `O_{2m+2}` of the codimension-one subtori of `A_M` that are kernels
  of roots. The number of root hyperplanes separating two chambers is their gallery
  distance. When `M ≤ SO_{2m+2}`, these objects correspond to those of `SO_{2m+2}`, and
  the statement follows from the connected case. The other case needs a separate
  argument, because of the following example.
- `a_M` can be smaller than `a_{M°}`. For a flag without wing whose last cut is `m`,
  with `d` a square, `M° = GL_{n_1} × ⋯ × GL_{n_k} × SO_2` with split `SO_2 ≅ GL_1`.
  Then `M = M° ⋊ ⟨ε⟩` has `O_2` as middle factor, and `ε` inverts `SO_2`. So
  `dim a_M = k` while `dim a_{M°} = k + 1`, and `P(M)` in `O_{2m+2}` is not in bijection
  with `P(M°)` in `SO_{2m+2}`. The statement counts root Levi subgroups of the full group
  directly, so it covers this case.
