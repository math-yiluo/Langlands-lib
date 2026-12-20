# Jacquet operators of a packet table counting actual multiplicities

Source: H. Atobe, W. T. Gan, A. Ichino, T. Kaletha, A. Mínguez and S. W. Shin, *Local
intertwining relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3,
Appendix C, Definition C.2.1.

## Mathematical content

Let `G_n` be a classical group of the table. Let `ρ` be a unitary supercuspidal
representation of `GL_r(E)` and `x = (d - 1)/2`. Definition C.2.1 reads the derivative of an
irreducible `π` of `G_n` off the semisimplified normalized Jacquet module along the maximal
parabolic with Levi `GL_r(E) × G_{n-r}`. It is formed from the constituents
`ρ|det|^x ⊠ τ` of that module. The Jacquet operators of the table spectrum
(`Langlands.Endoscopy.CoTempered.TableSpectrum`) act on formal sums of irreducible classes of
the groups of the table. They are *actual* when the coefficient of `τ` in the image of `π` is
the Jordan–Hölder multiplicity of `ρ|det|^x ⊠ τ` in that Jacquet module.

## Lean declarations

- `LocalGroup.isNonarchimedean`: the group of points of a `LocalGroup` is nonarchimedean, by
  van Dantzig's theorem (`Topology.LocallyProfiniteProof.vanDantzig`). This makes the
  normalized Jacquet functor available.
- `TableLevi B E H H' n`: subgroups `P`, `M`, `U` of the group of `H` with
  `IsSemidirectDecomposition P M U` and `U` closed, together with an isomorphism of
  topological groups `M ≃ₜ* GL_n(E) × G_{H'}`, where `G_{H'}` is the group of points of `H'`.
- `TableLevi.Multiplicity L π ρ τ m`: `ρ ⊠ τ`, pulled back to `M` along the isomorphism, has
  Jordan–Hölder multiplicity `m` (`HasJordanHolderMultiplicity`) in the normalized Jacquet
  module of `π` along `P`.
- `TableJacquetData B E W` has three fields:
  - `levi H n H'`: an optional `TableLevi` for each pair of indices and rank;
  - `rank ρ`: the rank of the general linear group attached to a class `ρ` of `W`;
  - `seg ρ d`: a representation of `GL_{rank ρ}(E)`, intended as `ρ|det|^{(d-1)/2}`.
- `TableJacquetData.Count ρ d u u' m`: for ambient labels `u = (H, π)` and `u' = (H', τ)`,
  the multiplicity of `seg ρ d ⊠ τ` in the Jacquet module of the model of `π` along
  `levi H (rank ρ) H'`. It is `m = 0` when there is no such parabolic. The models are
  `LocalGroup.model` of the irreducible classes.
- `TableJacquetData.Actual D jac`: for every `ρ`, `d`, `u` and `u'`, `Count ρ d u u'` holds
  for the coefficient of `u'` in `jac ρ d (single u 1)`.
- `TableJacquetData.SegAttached D T attached`: each `seg ρ d` is `IsDetTwist T` of a
  unitarizable irreducible supercuspidal `ρ₀` with `attached ρ (rank ρ) ρ₀`, with exponent
  `(d - 1)/2`.

## Scope

This module records the data and the conditions. It does not prove the existence of the
parabolics. It also does not prove that the Jacquet modules have finite length, or that the
operators satisfying `Actual` exist. These are properties of actual classical groups, and a
supplied `TableJacquetData` must satisfy them.
