# Local components of Clozel's involution in matrix charts

Let `E/E₀` be a CM extension with conjugation `c = cmConjugation E₀ E`,
`D : CentralSimpleUnitaryData E₀ E A n` with `A` finite-dimensional over `E`,
`G = divisionGroup (E := E) (A := A)`, `p` a finite place of `E` and
`q = c(p)` (`conjFinitePlace E₀ p`). The local component
`θ_p = divisionLocalInvolution D p : G(E_q) ≃* G(E_p)` of Clozel's involution
(module `Langlands.Shimura.Unitary.DivisionAdelicInvolutionLocal`) is, in
matrix charts, an inner automorphism composed with the entrywise completion
isomorphism `α` and the inverse transpose `ι`. This module proves that and
deduces that `θ_p` exchanges local constituents that agree in matrix charts
with representations `π_p`, `π_q` satisfying `π_p ∘ α ≅ π_q ∘ ι`. This is
Clozel's local argument for Corollary 3.4 (Clozel 1991, p. 108), in the
Library's chart formulation `IsSplitLocalTransfer`.

## Declarations (namespace `Langlands.Shimura.HarrisClozel`)

General facts:

- `representationEquiv_apply_apply`: an equivalence `φ : ρ ≅ σ` of
  representations satisfies `φ (ρ g v) = σ g (φ v)`.
- `representationLinearEquiv ρ g`: the operator `ρ(g)` as a linear
  automorphism, with inverse `ρ(g⁻¹)`.
- `inverseTranspose_map`: `ι` commutes with entrywise application of a ring
  homomorphism to an invertible matrix.

Division group:

- `divisionMatrixChart v s : G(E_v) ≃* GL_m(E_v)` is the matrix chart of the
  division group at a finite place `v` given by an `E_v`-algebra isomorphism
  `s : CompletedAlgebra E A v ≃ₐ M_m(E_v)`: points are identified with units
  of `E_v ⊗_E A` (`affinePointsEquiv`) and then mapped by `s`. This is the
  chart `e` occurring in `IsSplitLocalTransfer` (module
  `Langlands.Shimura.Unitary.HarrisClozelGlobalJLStatement`), which asks for
  some `s` and an equivalence `π ∘ e ≅ τ`.
- `exists_divisionMatrixChart_divisionLocalInvolution`: for charts `s_q` at
  `q` and `s_p` at `p` there is `g ∈ GL_m(E_p)` with

  `e_p (θ_p u) = g · ι(α(e_q u)) · g⁻¹` for all `u ∈ G(E_q)`,

  where `α = Matrix.GeneralLinearGroup.map (finiteCompletionEquiv c p)`. This
  is `exists_matrixChart_unitsEquiv` (module
  `Langlands.GroupScheme.FiniteAlgebraSemilinearInvolutionChart`) for the
  compatible isomorphism `finiteCompletionEquiv c p : E_q ≃ E_p`, since
  `θ_p` is the `pointsEquiv` of that isomorphism.
- `nonempty_equiv_comp_divisionLocalInvolution`: let `π_p`, `π_q` be
  representations of `GL_{r+1}(E_p)`, `GL_{r+1}(E_q)` and `τ_p`, `τ_q`
  representations of `G(E_p)`, `G(E_q)` with
  `IsSplitLocalTransfer p π_p τ_p` and `IsSplitLocalTransfer q π_q τ_q`. If
  `π_p ∘ α ≅ π_q ∘ ι` (as representations of `GL_{r+1}(E_q)`), then
  `τ_p ∘ θ_p ≅ τ_q`.

## Proof of the transfer

Let `φ_p : π_p ∘ e_p ≅ τ_p`, `φ_q : π_q ∘ e_q ≅ τ_q`, `Φ : π_p ∘ α ≅ π_q ∘ ι`,
and `g` as in the chart formula. The equivalence is
`φ_q ∘ Φ ∘ π_p(g⁻¹) ∘ φ_p⁻¹`. For `u ∈ G(E_q)` write `h = ι(e_q u)`. Then
`φ_p⁻¹ ∘ τ_p(θ_p u) = π_p(g · ι(α(e_q u)) · g⁻¹) ∘ φ_p⁻¹`, and
`π_p(g⁻¹) π_p(g ι(α(e_q u)) g⁻¹) = π_p(α(h)) π_p(g⁻¹)` because
`ι ∘ α = α ∘ ι` (`inverseTranspose_map`). Next
`Φ ∘ π_p(α(h)) = π_q(ι(h)) ∘ Φ = π_q(e_q u) ∘ Φ` because `ι` is an involution,
and finally `φ_q ∘ π_q(e_q u) = τ_q(u) ∘ φ_q`.

The division part of the module sets the elaboration option
`backward.isDefEq.respectTransparency false`.

`representationLinearEquiv` uses the group action automorphism from `LinearActionAndDual`.
