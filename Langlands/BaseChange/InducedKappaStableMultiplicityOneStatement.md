# A `κ`-stable constituent of multiplicity one in a product of `κ`-stable irreducibles

The module `Langlands.BaseChange.InducedKappaStableMultiplicityOneStatement` states, as the
proposition `InducedKappaStableMultiplicityOneStatement.{u, uV}`, that the normalized parabolic
induction of irreducible `κ`-stable representations has a `κ`-stable irreducible constituent of
composition multiplicity one. The module states this and does not prove it.

## Statement

Data:

- a field `F : Type u` with `[ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]` (any characteristic), `n : ℕ` with `0 < n`, a block shape
  `B = (n₁, …, n_r)` of `n`, and a continuous homomorphism `κ : Fˣ →* Circle`;
- for each block `a`, a smooth complex representation `π a : SmoothRep.{0, u, uV} ℂ
  (GeneralLinear (B.size a) F)` that is irreducible and admissible and carries some endomorphism
  `A` with `IsKappaIntertwiner κ (π a).representation A`, that is, `A ≠ 0` and
  `π_a(g) ∘ A = κ(det g) · (A ∘ π_a(g))` for all `g`.

Write `i(π) = ((LocalFieldData.ofInstances F).normalizedProductInductionFunctor B).obj π` for the
normalized induction from the standard upper parabolic subgroup of type `B` (module
`Langlands.AllField.Representation.Induction.BlockFactors`).

Claim: there are a smooth representation `ρ₀ : SmoothRep.{0, u, max u uV} ℂ (GeneralLinear n F)`
and an endomorphism `A₀` of its space such that

- `ρ₀` is irreducible;
- `IsKappaIntertwiner κ ρ₀.representation A₀`;
- for every proof `hfin` that `i(π)` has finite length,
  `compositionMultiplicity ⟨i(π), hfin⟩ ρ₀ = 1` (module
  `Langlands.Representation.Smooth.IrreducibleCompositionFactors`).

Finite length is a proposition, so the last clause says that `ρ₀` occurs exactly once in a
composition series of `i(π)` whenever `i(π)` has finite length; it does by
`irreducibleProductFiniteLength` (module
`Langlands.AllField.Representation.Classification.IrreducibleProductFiniteLengthProof`). The
space of `ρ₀` lies in `Type (max u uV)`, the universe of the space of `i(π)`, where its
subquotients live.

## Mathematical source

For an irreducible `π` with a `κ`-intertwiner `A`, `A` is an isomorphism of the twist
`(κ ∘ det) ⊗ π` onto `π` (its kernel and image are invariant), so `π` is `κ`-stable; conversely
an isomorphism `(κ ∘ det) ⊗ π ≅ π` is a `κ`-intertwiner.

By Zelevinsky's classification (Theorem 6.1) every irreducible `π_a` is `⟨a_a⟩` for a unique
multisegment `a_a`. Twisting by a character of `Fˣ` commutes with parabolic induction, so
`(κ ∘ det) ⊗ ⟨a⟩ = ⟨κa⟩`, where `κa` twists every segment of `a` by `κ`; uniqueness of the
multisegment then gives `κa_a = a_a`. By Zelevinsky, Proposition 8.4, the irreducible
representation `ρ₀ = ⟨a₁ + ⋯ + a_r⟩` occurs in `⟨a₁⟩ × ⋯ × ⟨a_r⟩ = i(π)` with multiplicity one.
Since `κ(a₁ + ⋯ + a_r) = κa₁ + ⋯ + κa_r = a₁ + ⋯ + a_r`, `ρ₀` is `κ`-stable and carries a
`κ`-intertwiner.

Zelevinsky's paper continues Bernstein–Zelevinsky (1977), whose groups are defined over an
arbitrary non-archimedean local field (Introduction there); accordingly the statement has no
hypothesis on the characteristic of `F`.

## Sources

- I. N. Bernstein and A. V. Zelevinsky, *Induced representations of reductive p-adic groups I*,
  Ann. Sci. ENS (4) 10 (1977), 441–472, source ID `bernstein-zelevinsky-1977-induced-i`.
- A. V. Zelevinsky, *Induced representations of reductive p-adic groups II. On irreducible
  representations of GL(n)*, Ann. Sci. ENS (4) 13 (1980), 165–210, source ID
  `zelevinsky-1980-induced-ii`. Theorem 6.1 (classification by multisegments), printed p. 188;
  Proposition 8.4, printed p. 196: for multisegments `a₁, …, a_p` the representation
  `⟨a₁ + ⋯ + a_p⟩` occurs in `⟨a₁⟩ × ⋯ × ⟨a_p⟩` with multiplicity one.

## Use

`InducedKappaTwistedTraceDecompositionFromMultiplicityOneStatement` (module
`Langlands.BaseChange.InducedKappaTwistedTraceDecompositionReduction`) derives
`InducedKappaTwistedTraceDecompositionStatement` from this statement.
