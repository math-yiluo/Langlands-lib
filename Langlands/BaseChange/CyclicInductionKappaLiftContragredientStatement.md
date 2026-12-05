# The contragredient of a `κ`-lift

The module `Langlands.BaseChange.CyclicInductionKappaLiftContragredientStatement` states, as
the proposition `CyclicInductionKappaLiftContragredientStatement.{u, v, uV, uW}`, that if an
irreducible admissible representation `π` of `GL_{md}(F)` is a `κ`-lift of an irreducible
admissible representation `τ` of `GL_m(E)`, then the smooth contragredient `π̌` is a `κ`-lift of
the smooth contragredient `τ̌`. This is Henniart–Herb, 4.5, Proposition (c). The module states
the proposition and does not prove it.

## Notation (Library)

- The setting (`IsCyclicAlgebra σ₀ d`, `κ` with kernel `LocalClassField.normSubgroup F E`,
  the basis `b`, the element `e₀`, `IsKappaLift`) is that of
  `CyclicInductionDiscreteSeriesTemperedStatement` (module
  `Langlands.BaseChange.CyclicInductionDiscreteSeriesTemperedStatement`); see its page.
  `IsKappaLift b κ σ₀ e₀ τ hτ π hπ A c` (module `Langlands.BaseChange.KappaLift`) says that
  `c ≠ 0`, that `A` is a nonzero operator with `π(g) ∘ A = κ(det g) · A ∘ π(g)`, and that
  `tr(π(φ) ∘ A) = c · tr τ(f)` for all matching regularly supported Schwartz–Bruhat functions
  `φ` on `GL_{md}(F)` and `f` on `GL_m(E)` and all Haar measures.
- `smoothContragredient ρ` on `SmoothDual ρ` (module
  `Langlands.Representation.Smooth.Contragredient.Definitions`): the smooth contragredient `ρ̌`
  on the smooth vectors of the algebraic dual.

## Statement

The binders are those of `CyclicInductionDiscreteSeriesTemperedStatement.{u, v, uV, uW}`:
`F : Type u` a nonarchimedean local field of characteristic zero, `E : Type v` a
nonarchimedean local field with `[Algebra F E] [FiniteDimensional F E] [IsModuleTopology F E]`,
`σ₀ : E ≃ₐ[F] E` and `d m : ℕ` with `IsCyclicAlgebra σ₀ d` and `0 < m`, a continuous
`κ : Fˣ →* Circle` with `κ.ker = LocalClassField.normSubgroup F E`, an `F`-basis `b` of `E`, and
`e₀ ≠ 0` with `σ₀ e₀ = (-1) ^ (m * (d - 1)) * e₀`. For every irreducible
`τ : Representation ℂ (GeneralLinear m E) W` (`W : Type uW`) with `hτ : IsAdmissible τ`, every
irreducible `π : Representation ℂ (GeneralLinear (m * d) F) V` (`V : Type uV`) with
`hπ : IsAdmissible π`, every linear endomorphism `A` of `V` and every `c : ℂ` with
`IsKappaLift b κ σ₀ e₀ τ hτ π hπ A c`, there exist proofs
`hτ' : IsAdmissible (smoothContragredient τ)` and `hπ' : IsAdmissible (smoothContragredient π)`,
a linear endomorphism `A'` of `SmoothDual π` and `c' : ℂ` with

`IsKappaLift b κ σ₀ e₀ (smoothContragredient τ) hτ' (smoothContragredient π) hπ' A' c'`.

## Formulation

- **The source.** Henniart–Herb, 4.5 (printed p. 149): "Let `τ ∈ Π(H)` and assume `τ` lifts to
  `π ∈ Π(G)`. … (c) The contragredient `π̌` lifts `τ̌`." Here `Π(H)` and `Π(G)` are the
  classes of irreducible admissible representations of `H = GL_m(E)` and `G = GL_{md}(F)`, so
  the statement assumes `τ` and `π` irreducible and admissible.
- **Intertwiner and constant.** `IsKappaLift` carries an intertwiner and a nonzero constant; the
  lifting relation of the source asserts their existence. The statement asserts the existence of
  an intertwiner `A'` of `π̌` and a constant `c'` (nonzero, as part of `IsKappaLift`), without
  specifying them.
- **Admissibility.** `IsKappaLift` takes admissibility proofs as arguments, so the statement
  asserts that `τ̌` and `π̌` are admissible. For representations of `GL_n` over a nonarchimedean
  local field this holds for every admissible representation
  (`Langlands.isAdmissible_smoothContragredient_of_compact_cofinal`, module
  `Langlands.Representation.Smooth.Contragredient.AdmissibleDualityProof`).
- **The element `e₀`.** `τ̌` is a representation of the same group `GL_m(E)` as `τ`, so the same
  `e₀` serves for both lifting relations.
- **The source's proof.** Henniart–Herb deduce (c) from their Proposition 3.11 and the
  description of the contragredient of an irreducible admissible representation of `GL_n` as
  `g ↦ π(ᵗg⁻¹)` (Gelfand–Kazhdan), in `G` and in `H`.

## Source

G. Henniart and R. Herb, *Automorphic induction for GL(n) (over local non-archimedean
fields)*, Duke Math. J. 78 (1995), 131–192, source ID `henniart-herb-1995-induction`, SHA-256
`5e753525048b08007d9605baa9019c8e792512887305ec2e39ae9c3bee6a963e` (PDF page = printed
page − 130). Proposition 4.5, printed p. 149.
[DOI](https://doi.org/10.1215/S0012-7094-95-07807-7)
