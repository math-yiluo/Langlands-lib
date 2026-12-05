# Semistandard indices as standard indices of a perturbed chamber

The module proves that every intrinsic semistandard spectral index of a maximal split
torus is a standard index once the generic cocharacter defining the minimal parabolic is
chosen suitably. Waldspurger (2003), registered as `waldspurger-2003-plancherel`, works
with the semistandard Levi subgroups containing a fixed maximal split torus; the module
lets results stated for standard Levi subgroups of one generic chamber be applied to each
of them. The statement and its proof are derived content, not a result of the source.

## `exists_generic_isStandardCocharacter`

For a split torus `S`, a generic cocharacter `ν` and an arbitrary cocharacter `ζ`, the
theorem gives a generic `ξ` and a finite set `I` of `ξ`-simple roots with
`IsStandardCocharacter i ξ (RationalPointFamily.rootSet i ξ I) ζ`.

The proof takes `N = 1 + Σ_α |⟨α, ν⟩|`, the sum over the finite set of relative roots
(`IsSplitTorus.finite_relativeRoots`), and `ξ = N • ζ + ν`. Then
`⟨α, ξ⟩ = N⟨α, ζ⟩ + ⟨α, ν⟩` with `|⟨α, ν⟩| < N` for every relative root `α`, so:

- if `⟨α, ζ⟩ ≠ 0`, then `⟨α, ξ⟩` is nonzero with the sign of `⟨α, ζ⟩`;
- if `⟨α, ζ⟩ = 0`, then `⟨α, ξ⟩ = ⟨α, ν⟩ ≠ 0` because `ν` is generic.

Hence `ξ` is generic, and every `ξ`-positive root `α` has `⟨α, ζ⟩ ≥ 0`. The set `I` is
the set of `ξ`-simple roots `α` with `⟨α, ζ⟩ = 0`; it is finite by
`IsSplitTorus.finite_simpleRelativeRoots`. The three clauses of `IsStandardCocharacter`
are then: the root set of `I` consists of `ξ`-simple roots
(`RationalPointFamily.rootSet_subset`), `ζ` vanishes on it (by the choice of `I`), and
every `ξ`-simple root outside it pairs strictly positively with `ζ`. For the last clause,
such a root is `ξ`-positive, so `⟨α, ζ⟩ ≥ 0`; equality would put it in `I`.

## `exists_standardIndex_eq`

For a connected reductive `G`, a maximal split torus `i`, a generic `ν` and a
`CocharacterPresentation hG p` of a semistandard index `p`, the theorem gives a generic
`ξ`, a set `I` of `ξ`-simple roots for which the presenting cocharacter is standard, and
the equality `standardIndex hG hi hξ I = p`. It applies the previous theorem to the
presenting cocharacter (the torus is split by `IsMaximalSplitTorus.isSplitSubtorus`),
rewrites the standard index as the index of that cocharacter by
`SemistandardSpectralIndex.ofStandard_eq_ofCocharacter`, and concludes with the
presentation's `index_eq`.
