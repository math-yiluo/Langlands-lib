# Ingredients for products of two cuspidal genuine representations

This module defines three notions that appear in Proposition 6.10 of
Kaplan, Lapid and Zou (printed p. 1081, PDF p. 41), on the
Bernstein–Zelevinsky product of two cuspidal genuine representations
of covers of general linear groups:

1. the twist \(\pi\mapsto\pi\nu^s\) of a genuine smooth representation
   by a real power of \(\nu=|\det|\circ\mathrm{pr}\);
2. quasicuspidality of a representation of a whole cover of
   \(\mathrm{GL}_r(F)\): the coinvariants of the lifted unipotent
   radical of every proper standard parabolic subgroup vanish;
3. the family over the two blocks of the two-block shape
   \((r_1,r_2)\) whose entries are given elements of the two slots.

It proves that the twisting character is trivial on the coefficients
and has open kernel, and that quasicuspidality is invariant under
intertwining equivalences. This module does not state Proposition 6.10
itself.

## Setting

- `F` is a nonarchimedean local field:
  `[Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]`. `GeneralLinear r F` carries the
  Library's topology.
- For the real-power twist: `A` is a commutative group, `G` a group,
  `r : ℕ`, `ι : A →* G` a homomorphism (the inclusion of the
  coefficients) and `p : G →* GeneralLinear r F` a homomorphism (the
  projection to \(\mathrm{GL}_r(F)\)). From
  `isOpen_ker_kpRealPowerCharacter` on, `G` has a topology (no
  compatibility with the group structure is assumed) and
  `hp : Continuous p`. The twist also uses `hpι : ∀ a, p (ι a) = 1` and
  `ε : FaithfulCoefficientCharacter A`, an injective homomorphism
  `A →* ℂˣ`. `GenuineSmoothRep ι ε` (module `GenuineSmooth`) is the
  full subcategory of smooth complex representations of `G` on which
  each `ι a` acts by the scalar `ε a`.
- For quasicuspidality: `n : ℕ` with `hn : (n : F) ≠ 0`,
  `σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F)` a
  central cocycle with extension `σ.Extension`, and
  `D : LocalSplitData (projection σ)` (module `LocalSplitTopology`) a
  local splitting of the projection over an open subgroup, which gives
  `σ.Extension` its group topology `D.topology`.

These are the same settings as in the module `KPWeakEquivalence` (for
the twist) and the module `GenuineParabolicFunctors` (for the
parabolic subgroups). The whole cover of \(\mathrm{GL}_r(F)\) is the
instance `ι := NormalizedTwoCocycle.Extension.inl σ`,
`p := projection σ`, `hp := D.continuous_projection`,
`hpι := NormalizedTwoCocycle.Extension.projection_inl σ`.

## Declarations

### The real-power twist

- `kpRealPowerCharacter p s`, for `s : ℝ`: the character
  \(g\mapsto|\det(p\,g)|^s\) of `G` with values in `ℂˣ`. It is defined
  as the composite with `p` of the Library's
  `realPowerCharacter (JacquetLanglands.determinantNorm F r) s`
  (module `Langlands.Representation.Twist.RealPower`), where
  `JacquetLanglands.determinantNorm F r` (module
  `Langlands.JacquetLanglands.EssentiallySquareIntegrable`) is
  \(g\mapsto|\det g|\) on \(\mathrm{GL}_r(F)\) with values in the
  positive real units, for the Library's
  `LocalField.residueNormalizedAbsoluteValue F`, and
  `realPowerCharacter ν s` is \(g\mapsto\nu(g)^s\) embedded in the
  complex units. `coe_kpRealPowerCharacter` (by `rfl`) gives the value
  as the real number
  `LocalField.residueNormalizedAbsoluteValue F (det (p g)) ^ s`, cast
  to `ℂ`.
- `kpRealPowerCharacter_coefficient ι p hpι s`: the character is
  trivial on the image of `ι`, since `p (ι a) = 1`.
- `isOpen_ker_kpRealPowerCharacter p hp s`: its kernel is open in `G`.
  The kernel is the inverse image under the continuous map `p` of the
  kernel of `realPowerCharacter (JacquetLanglands.determinantNorm F r) s`
  on \(\mathrm{GL}_r(F)\). That kernel contains the kernel of
  \(|\det|\) (`ker_le_realPowerCharacter_ker`), which is open
  (`JacquetLanglands.isOpen_determinantNorm_ker`); the Library's
  `isOpen_ker_realPowerCharacter` concludes in the topological group
  \(\mathrm{GL}_r(F)\).
- `kpRealPowerTwist ι p hp hpι ε s`: the endofunctor
  \(\pi\mapsto\pi\nu^s\) of `GenuineSmoothRep ι ε`, namely
  `GenuineSmoothRep.twistFunctor` (module `KPWeakEquivalence`) for
  `kpRealPowerCharacter p s`. `kpRealPowerTwist_obj_representation`
  (by `rfl`) gives the action as
  `Langlands.twist (kpRealPowerCharacter p s) π`, that is
  \(g\mapsto|\det(p\,g)|^s\,\pi(g)\) on the same carrier. Morphisms are
  not changed.

### Quasicuspidality on the whole cover

- `IsKPQuasicuspidal σ D hn ρ`, for a complex representation
  `ρ : Representation ℂ σ.Extension V`: for every block shape
  `C : BlockShape r` with `C.parabolic F ≠ ⊤`, the coinvariants
  `Jacquet.Coinvariants ρ U` (module
  `Langlands.Representation.Jacquet.Coinvariants`) are a subsingleton,
  where `U` is the radical of the covered standard parabolic
  `kpParabolicTriple σ D hn C` (module `GenuineParabolicFunctors`).
  That radical is the image of the unipotent radical of the standard
  parabolic subgroup of shape `C` under the unique homomorphic lift of
  it into the cover (the Library's `blockUnipotentSplitting`, module
  `BlockUnipotentLifts`, a `Unique` type of lifts, as used by
  `blockCoverParabolicTriple`, module `CoverParabolic`). Neither
  smoothness, admissibility nor irreducibility is part of the
  predicate.
- `isKPQuasicuspidal_iff_of_equiv σ D hn e`: for an intertwining
  equivalence `e : ρ.Equiv ρ'`, `ρ` is quasicuspidal exactly when `ρ'`
  is (from the Library's `Jacquet.coinvariants_subsingleton_iff`).

The condition `C.parabolic F ≠ ⊤` selects the proper standard
parabolic subgroups, as in the Library's
`GeneralLinear.IsSupercuspidal` (module
`Langlands.Representation.Classification.Supercuspidal`). The standard
parabolic subgroup of a shape with one block is all of
\(\mathrm{GL}_r(F)\); for a shape with at least two blocks it is proper,
since it does not contain matrices with a nonzero entry below the
diagonal blocks. This equivalence is a remark and is not stated in
Lean. Unlike `GeneralLinear.IsSupercuspidal`, the predicate tests only
the standard parabolic subgroups and does not include admissibility.

### Two-block families

- `twoBlocksFamily h₁ h₂ x₁ x₂`, for a family of types `T : ℕ → Sort _`,
  `h₁ : 0 < r₁`, `h₂ : 0 < r₂`, `x₁ : T r₁` and `x₂ : T r₂`: the
  dependent function on the two blocks of the Library's two-block shape
  `Shahidi.twoBlocks r₁ r₂ h₁ h₂` (module
  `Langlands.Representation.Shahidi.TwoBlocks`, block sizes
  `![r₁, r₂]`) with value `x₁` at the first block and `x₂` at the
  second (`twoBlocksFamily_zero`, `twoBlocksFamily_one`, by `rfl`). It
  is built with `Fin.cons`, as the Library's `Shahidi.twoBlockLeviEquiv`
  builds elements of the two-block Levi. The value at block `i` has type
  `T ((Shahidi.twoBlocks r₁ r₂ h₁ h₂).size i)`, which is definitionally
  `T r₁` or `T r₂`. Its purpose is to package an ordered pair
  \((\rho_1,\rho_2)\) of representations of the covers of
  \(\mathrm{GL}_{r_1}(F)\) and \(\mathrm{GL}_{r_2}(F)\) as the family,
  indexed by the blocks of \(\beta=(r_1,r_2)\), of inputs of a
  metaplectic tensor product \((\rho_1\otimes\rho_2)_\omega\) on the
  cover of the Levi subgroup \(M_\beta\) (Kaplan, Lapid and Zou, (4.8),
  p. 1066), as in Proposition 6.10.

## Comparison with Kaplan, Lapid and Zou

References give printed pages of Kaplan, Lapid and Zou; the PDF page is
the printed page minus 1040.

- The character \(\nu\). On p. 1061 Kaplan, Lapid and Zou let \(\nu\)
  be the character \(|\det\cdot|_F\) of \(\mathrm{GL}_r(F)\), and on
  p. 1072 they write \(\nu\) for the character \(|\det|\circ p\) of the
  cover, with \(p\) the projection. In Proposition 6.10 (p. 1081) they
  twist a representation \(\rho\) of the cover by \(\nu^s\) for real
  \(s\). `kpRealPowerTwist` is this twist for
  `p := projection σ`. The module uses the residue-normalized
  absolute value of \(F\), for which a uniformizer has absolute value
  \(q^{-1}\), \(q\) the order of the residue field (the Library's
  `LocalField.residueNormalizedAbsoluteValue_uniformizer`); this is the
  usual normalization of \(|\cdot|_F\).
- Cuspidality. On p. 1070 (§5.4) Kaplan, Lapid and Zou recall that a
  representation of \(G_\beta\) is cuspidal if all its matrix
  coefficients are compactly supported modulo the centre, or
  equivalently all its proper Jacquet modules are trivial. Their
  Jacquet modules are attached to standard parabolic subgroups, with
  unipotent radicals identified with their images under the unique
  splitting \(s_U\) of (4.4) (p. 1063), and normalized by a modulus
  character, which does not affect vanishing. For \(\beta=(r)\), the
  vanishing of the proper Jacquet modules is `IsKPQuasicuspidal`; the
  lift used by `kpParabolicTriple` is the unique one, so it is
  \(s_U\). The definition by
  matrix coefficients is not formalized here. A Jacquet module along a
  parabolic subgroup conjugate to a standard one is isomorphic, up to
  transport by the conjugating element, to a standard one, so testing
  standard parabolic subgroups suffices; this is a remark and is not
  stated in Lean.
- In Proposition 6.10 the representations \(\rho_i\) are irreducible
  genuine cuspidal representations of the covers \(G_{r_i}\); by the
  convention of §2 (printed p. 1044, PDF p. 4), every representation in
  the paper is smooth. `IsKPQuasicuspidal`
  carries only the vanishing condition, so such a \(\rho_i\)
  corresponds to an irreducible object of `GenuineSmoothRep` (smooth
  and genuine) whose representation satisfies `IsKPQuasicuspidal`.

The definitions of the twist and of quasicuspidality are made for
arbitrary `G`, `ι`, `p` and for an arbitrary cocycle `σ` with an
arbitrary local splitting `D`; these hypotheses do not fix a
Kazhdan–Patterson cover. For the cover \(G_r\) of Kaplan, Lapid and
Zou with parameter \(c\) (§4.1, printed pp. 1061–1062, PDF
pp. 21–22), `σ` is `kpPullbackCocycle σ₀ H c` (module `Pullback`) and
`D` is `nonarchimedeanKPSplitData hζ σ₀ H c S s hs` (module
`NonarchimedeanCoverTopology`), with the inputs `hζ`, `H`, `σ₀`, `S`,
`s` and `hs` described in the section "Generality" of the page of the
module `KPWeakEquivalence`, including the choice of the representative
`σ₀`; the cover then carries the topology `D.topology`, and the twist
is taken with `ι := NormalizedTwoCocycle.Extension.inl σ`,
`p := projection σ`, `hp := D.continuous_projection` and
`hpι := NormalizedTwoCocycle.Extension.projection_inl σ`.

## Sources

Kaplan, Lapid and Zou, *Classification of irreducible representations
of metaplectic covers of the general linear group over a
non-archimedean local field*, Represent. Theory 27 (2023), 1041–1087,
[doi:10.1090/ert/659](https://doi.org/10.1090/ert/659): the
convention that representations are smooth, printed p. 1044 (PDF
p. 4); §4.1, printed pp. 1061–1062 (PDF pp. 21–22); \(\nu\) on
\(\mathrm{GL}_r(F)\), printed p. 1061 (PDF p. 21); the splitting
\(s_U\) of (4.4), printed p. 1063 (PDF p. 23); cuspidality, §5.4,
printed p. 1070 (PDF p. 30); \(\nu=|\det|\circ p\) on the cover,
§6.1, printed p. 1072 (PDF p. 32); Proposition 6.10, printed p. 1081
(PDF p. 41).
