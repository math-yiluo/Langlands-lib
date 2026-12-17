# Translating both limits along a simple wall

Let $Δ$ be a positive system of a compact Cartan and $β$ one of its simple
roots. `reversePositiveRoot Δ β` denotes $(Δ\setminus\{β\})\cup\{-β\}$.
The set operation makes sense without any root hypotheses. The translation
argument uses a positive system on each side.

For a finite-dimensional module and a weight vanishing on the coroot vector
of $β$, `positive_root_apply_eq_zero_of_onWall` proves that a weight vector
killed by the negative root space is killed also by the positive one. On a
group of inner type take the root $\mathfrak{sl}_2$ triple and reverse it.
The nonzero vector is primitive of weight zero, so the first power of the
lowering operator kills it by `pow_toEnd_f_eq_zero_of_eq_nat`. The positive
root space is one-dimensional, which gives the assertion for every vector
in that space.

Consequently the same finite irreducible Hilbert factor on a connected group
works in both chambers when its bottom weight vanishes on the coroot vector.
Indeed its original bottom vector is cyclic and is killed by all the new
negative roots. Dominance of a parameter pairing to zero with $β$ also passes
to the adjacent system by negation of the coroot vector.

`exists_unitaryTranslatedLimits_of_adjacent` takes two limits at $λ+μ$ for
these chambers. Here $λ$ and $μ$ are dominant, $λ$ pairs to zero with $β$,
$μ$ is analytically integral and vanishes on the coroot vector, and both
target data at $λ$ are nondegenerate. Apply `exists_unitaryTranslatedLimit`
twice with a common tensor factor of bottom weight $-μ$. The resulting
irreducible unitary limits at $λ$ use the full translated blocks. By
`IsUnitaryTranslatedLimit.equivalent_at` the block character can be written
with either positive system, using `CompactCartanSliceChamber`.

`exists_fineTranslatedLimits_simpleWallShift` specializes to $μ=2ρ_Δ-β$
when $λ-ρ_Δ$ is analytically integral and $λ$ is regular on compact roots.
Then $β$ is noncompact. `CayleySimpleWallShift` supplies the two upper
unitary limits and the hypotheses on the shift. Regularity on compact
roots gives nondegeneracy in both chambers and fineness of the two lower
limits by `ConnectedCompactCartanReflection`. This result concerns the
constituents and their translations. It does not identify a translated
parabolic induction.
