# Descent of connected reductivity from an algebraic closure (proof)

The module `Langlands.Endoscopy.Nonstandard.ReductiveDescentProof` proves
`Langlands.Endoscopy.Nonstandard.ReductiveDescentStatement` (module
`Langlands.Endoscopy.Nonstandard.OrbitMeasuresReduction`) as the theorem
`Langlands.Endoscopy.Nonstandard.reductiveDescent`.

Let `K` be an algebraic closure of `F` and `b = algebraBaseMap F K`. By
`fieldExtension_fpqc`, `b` is surjective, flat and quasi-compact. Assume that the
base change `G_K` is connected reductive. Each field of `IsConnectedReductive G` is
then obtained as follows.

- Smoothness: `smooth_of_baseChange`, fpqc descent of smoothness.
- Affineness: `MorphismProperty.of_pullback_snd_of_descendsAlong` for
  `IsAffineHom` along surjective, flat and quasi-compact maps. This is Mathlib's
  fpqc descent of affine morphisms.
- Connectedness: `connectedSpace_of_baseChange`. The projection `G_K → G` is
  surjective, so the image of the connected space `G_K` is all of `G`.
- Geometric unipotent radical: `ReductiveDescentProof.geometricRadical`.
  Let `K̄ = AlgebraicClosure K`, `F̄ = AlgebraicClosure F` and
  `r : Spec K̄ → Spec F`. The base change of `G_K` to `K̄` is isomorphic to `G_r`
  (`Descent.pullbackComparison`, using `toAlgebraicClosure K ≫ b = r`). So the
  hypothesis gives triviality of the unipotent radical of `G_r`
  (`HasTrivialUnipotentRadical.of_iso`). Since `K̄` is algebraic over `F`, it is an
  algebraic closure of `F`. Then `IsAlgClosure.equiv` gives an `F`-isomorphism
  `e : K̄ ≃ F̄`, and `d = Spec e` satisfies `d ≫ r = toAlgebraicClosure F`. The
  property passes to the base change of `G_r` along the bijective ring map `e`
  (`HasTrivialUnipotentRadical.baseChange_of_bijective`). That base change is
  isomorphic to `G_{F̄}` (`Descent.pullbackComparison` again).

The argument for the radical reverses the one in
`IsConnectedReductive.geometricRadical_baseChange_of_algebraicExtension`
(module `Langlands.GroupScheme.Reductive.AlgebraicExtensionAscent`).
