# The trace of global sections along a finite geometric étale torsor

`Langlands/Geometry/EtaleTorsorSectionTrace.lean`, namespace
`Langlands.Geometry.EtaleTorsorTrace`.

Let `P : Action X.Etale Γ` be a finite geometric torsor over a scheme `X` with finite group `Γ`
(`IsFiniteGeometricTorsor X P`), with total scheme `P.V.left`, structure map
`π = proj P : P.V.left ⟶ X` and deck automorphisms `σ_γ = deck P γ`. For a sheaf `F` of
`R`-modules on the small étale site of `X`, a global section of the restriction `π^* F` is a
section of `F` over the étale `X`-scheme `P.V`. Summing its translates by `Γ` gives a section that
descends to `X`; this is the trace `GaloisCovering.traceSections` along the Galois covering
`galoisCovering P hP` of `Langlands.Geometry.EtaleTorsorGaloisCovering`. The module packages it
as a natural transformation of global-section functors and proves its two composites with the
restriction map `sectionsMap π R` (from `Langlands.Geometry.EtalePullback`): restriction followed
by trace is multiplication by `|Γ|`, and trace followed by restriction is the sum of the section
maps of the deck automorphisms. The derived versions of these identities are in
`Langlands.Geometry.EtaleTorsorCohomologyTrace`.

## Declarations

- `proj P`, `deck P γ`: the structure map of the total scheme and the deck automorphism of `γ`
  (abbreviations); `deck_comp P γ : deck P γ ≫ proj P = proj P`.
- `topObj P`: the final object of the small étale site of `P.V.left`, seen as an étale
  `X`-scheme through `π`; `fromV P : P.V ⟶ topObj P` and `toV P : topObj P ⟶ P.V` are the
  identifications in both directions (`fromV_left_hom`); `topObj_hom_ext` says two endomorphisms
  of `topObj P` lying over the same deck automorphism are equal.
- `restrictionCongr_hom_app_app`, `restrictionComp_hom_app_app`: the components on sections of
  the identifications `restrictionCongr` (for equal étale maps) and `restrictionComp` (for a
  composite) of `Langlands.Geometry.EtalePullback` are maps of `F` along identity arrows of
  schemes.
- `traceNat P R hP`: `traceSections` of `galoisCovering P hP`, as a natural transformation from
  sections over `P.V` to sections over the final object of `X.Etale`.
- `fromVNat P R`: restriction of sections from `topObj P` to `P.V`, natural in the sheaf.
- `sectionTrace P R hP : restriction π ⋙ sections P.V.left R ⟶ sections X R`, the trace of
  global sections, defined as `fromVNat` followed by `traceNat`, conjugated by the
  identifications `EtaleDerivedSections.sectionsIso` of global sections with sections over the
  final object.
- `deckCoeff P R γ : restriction π ⋙ restriction σ_γ ≅ restriction π`, the identification
  `σ_γ^* π^* ≅ (π ∘ σ_γ)^* = π^*`.
- `deckSections P R γ`: the endomorphism of `restriction π ⋙ sections P.V.left R` given by the
  section map `sectionsMap σ_γ R` followed by `deckCoeff`.
- `terminal_from_topObj`, `fromV_terminal_from`: factorizations of the arrow to the final object
  through `toV`, `fromV` and the covering projection.
- `sectionsMap_sectionTrace`: `sectionsMap π R ≫ sectionTrace P R hP = Fintype.card Γ • 𝟙 _`.
- `terminalSectionsMap_deckCoeff`: on sections over the final object, the deck section map
  followed by `deckCoeff` is the map of `F` along `toV P ≫ (P.ρ γ).asHom ≫ fromV P`.
- `sectionTrace_sectionsMap`:
  `sectionTrace P R hP ≫ sectionsMap π R = ∑ γ : Γ, deckSections P R γ`.

## Proofs

Both composites are checked componentwise on a sheaf `F` after cancelling the `sectionsIso`
conjugations. For `sectionsMap_sectionTrace`, the section `s` of `F` over the final object is
restricted to `P.V` along `fromV ≫ terminal.from`, which is the covering projection
(`fromV_terminal_from`); then `GaloisCovering.traceSections_restrict` gives `|Γ| • s`. For
`sectionTrace_sectionsMap`, the arrow `topObj P ⟶ ⊤` factors as `toV` followed by the covering
projection (`terminal_from_topObj`), and `GaloisCovering.restrict_traceSections` writes the
restricted trace as the sum over `γ` of the restrictions along the deck transformations; each
summand is identified with the corresponding component of `deckSections` by
`terminalSectionsMap_deckCoeff`. That lemma unfolds the deck section map and the components of
`restrictionComp` and `restrictionCongr` into maps of `F`, and compares the two resulting
endomorphisms of `topObj P` with `topObj_hom_ext`: both lie over `σ_γ`, and `topObj_hom_ext`
holds because maps into the final object of `P.V.left.Etale` are unique.
