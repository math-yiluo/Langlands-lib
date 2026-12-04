# Exactness of the local Fourier transforms from their concentration in degree one

The module `Langlands.Correspondence.Laumon.LocalFourierExactReductionStatement`, namespace
`Langlands.Henniart.Laumon`, defines one proposition. It states the proposition and proves
nothing.

## The statement

`LocalFourierExactReductionStatement` is the implication

`LocalFourierConcentrationStatement.{u} → LocalFourierExactStatement.{u}`

between two propositions of `Langlands.Correspondence.Laumon.LocalFourierComparison`, both in the
universe `u` of the finite field `k`. `LocalFourierComparison.md`, section "Support and
exactness", describes both. In short, for a finite field `k`, a prime `ℓ` with
`ringChar k ≠ ℓ` and a nontrivial additive character `ψ : k → ℚ̄_ℓ`:

- `LocalFourierConcentrationStatement` gives a `LocalFourierSystem k` such that, for every phase
  `φ : LocalFourierPhase` and every lisse sheaf `V` on the punctured trait, the unshifted local
  vanishing cycles `P` of the input of `V` (`localFourierVanishingCycles`) satisfy
  `IsLocalFourierConcentrated`. The three conjuncts say that `P` restricts to zero on
  `η ×_k s̄'`, the complement of the closed pair in the strict special fibre, that its cohomology sheaves vanish in every degree `n ≠ 1`, and
  that the degree-one stalk with its arithmetic action is a continuous finite-model
  representation.
- `LocalFourierExactStatement` gives a `LocalFourierSystem k` such that, for every phase `φ`, the
  predicate `IsLocalFourierExact` holds. A distinguished triangle `V₁ ⟶ V₂ ⟶ V₃ ⟶ V₁[1]` of
  degree-zero lisse inputs (`localFourierInput`) induces maps `F₁` and `F₂` on the degree-one
  stalks (`localFourierStalkMap`). The predicate says that `F₁` is injective, `F₂` is surjective
  and the range of `F₁` is the kernel of `F₂`.

The system in the conclusion need not be the system that the hypothesis provides. The maps
`localFourierStalkMap` depend on the system's maps on vanishing cycles, and concentration does not
constrain those maps.

## Provenance

The statement is derived: it is the implication that Laumon proves. Laumon (1987), (2.5.1),
printed p. 165, reads: "Les assertions (i) a), (ii) a) et (iii) a) de (2.4.3) résultent
immédiatement de (2.4.2.2)." Assertions (i) a), (ii) a) and (iii) a) of Théorème (2.4.3), printed
pp. 163–164, say that the three local Fourier transforms are exact functors. Proposition
(2.4.2.2), printed p. 163, says that the vanishing cycles of `pr^*(V_!) ⊗ ℒ_ψ(π/π')` and of the
two other kernels are concentrated on `t ×_k η̄'` and have nonzero cohomology only in degree one.
The local Fourier transforms of Définition (2.4.2.3) are the degree-one cohomology of these
vanishing cycles at `(t, η̄')`. The kernel and the vanishing cycles send a short exact sequence of
inputs to a distinguished triangle. The long exact cohomology sequence of its stalks then reduces
to a short exact sequence in degree one.

`LocalFourierConcentrationStatement` is the Library's formulation of (2.4.2.2), with the
finite-model condition on the degree-one stalk added. The implication uses only the vanishing of
the cohomology sheaves outside degree one, but it takes the published proposition as a whole.

[Laumon 1987](https://www.numdam.org/item/PMIHES_1987__65__131_0/)
