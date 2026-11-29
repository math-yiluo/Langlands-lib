# Intertwining of representations coinduced to a subgroup

This module proves Mackey formulas for intertwining of algebraically coinduced complex
representations. It uses `Intertwines` from `RepresentationIntertwining` to express nonvanishing
of the intertwining space. In the compact-open setting of Bushnell–Kutzko (1993), the Library
self-intertwining space for `ρ` at `x` is the space of maps from `h ↦ ρ(x h x⁻¹)` to `ρ` on
`x⁻¹ K x ∩ K`. This is the space in Proposition (4.1.1) at `g = x⁻¹`. Evaluation there
identifies it with the subspace of `ℋ(G, ρ̌)` supported on `K x⁻¹ K`. The transpose-and-invert
anti-isomorphism on printed p. 143 sends that subspace to the subspace of `ℋ(G, ρ)` supported
on `K x K`.

## Symmetry

- `exists_intertwiningMap_ne_zero_symm`: between semisimple representations of a group, a
  nonzero map in one direction gives a nonzero map back. A complement of the kernel embeds in
  the target, and the published `exists_intertwining_ne_zero_of_semisimple` extends its
  inverse.
- `intertwines_inv_of_semisimple`: if the restrictions to the common domain are semisimple,
  then `x` intertwines `ρ₁` with `ρ₂` only if `x⁻¹` intertwines `ρ₂` with `ρ₁`.

## One-sided Mackey formula

`intertwines_coind_iff` takes `K ≤ Γ ≤ G`, a finite-dimensional representation `ρ` of `K` and a
finite-dimensional representation `τ` of `M ≤ G`. Then `x ∈ G` intertwines `τ` with the
coinduction of `ρ` to `Γ` exactly when `xγ` intertwines `τ` with `ρ` for some `γ ∈ Γ`. The
intertwining space at `x` is the space of maps from `τ` conjugated by `x`, restricted to
`x⁻¹Mx ∩ Γ`, into the restricted coinduction. Inside `Γ`,
`exists_intertwines_of_intertwiner_to_coind` and `exists_intertwiner_to_coind_of_intertwines`
give the Mackey formula in each direction. Intertwining at `γ ∈ Γ` in this computation
corresponds to intertwining in `G` at `xγ`.

## Invariance

- `Intertwines.restrict`: intertwining passes to restrictions to subgroups.
- `Intertwines.mul_mul` and `intertwines_mul_mul_iff`: intertwining by `k₁ x k₂`, with
  `kᵢ` in the two groups, is equivalent to intertwining by `x`. The intertwiner is composed with
  the actions of `k₂⁻¹` and `k₁⁻¹`.
- `Intertwines.of_equiv`: intertwining depends only on equivalence classes.
- For a representation of `G` on a nonzero carrier, `intertwines_comp_subtype` shows that every
  `x ∈ G` intertwines its two subgroup restrictions through the action of `x⁻¹`.
- For `N` normal in `G`, `equiv_conjNormal_of_intertwines` applies Schur's lemma to an irreducible
  representation `η` of `N`. If `g ∈ G` intertwines `η` with itself, then `η` is equivalent to
  its conjugate by `g`.

## Finite-index triviality

`TrivialOnFiniteIndex ρ` says that `ρ` is trivial on some subgroup of finite index. A
representation with open kernel on a compact group satisfies it. For finite-dimensional smooth
representations of compact open subgroups of `GL_N(F)`, the intersection of the stabilizers of
a finite basis is an open kernel. The Library's `IsSmoothRepresentation` expresses the
open-kernel condition by triviality on the intersection with a sufficiently deep unit group.
Finite-index triviality implies semisimplicity
(`TrivialOnFiniteIndex.isSemisimpleRepresentation`). It is preserved by composition with
homomorphisms (`TrivialOnFiniteIndex.comp`) and by coinduction from a subgroup of finite index
(`TrivialOnFiniteIndex.coind`), through the normal core of the image of the kernel.

## Two-sided Mackey formula

`intertwines_coind_coind_iff` takes `Kᵢ ≤ Γᵢ` of finite index and finite-dimensional
representations `ρᵢ` of `Kᵢ` trivial on subgroups of finite index. Then `x` intertwines the
coinductions of `ρ₁` and `ρ₂` exactly when `γ₁ x γ₂` intertwines `ρ₁` with `ρ₂` for some
`γᵢ ∈ Γᵢ`. The proof applies the one-sided formula on the target, symmetry, the one-sided
formula again, and symmetry.

In the compact-open self-intertwining case, write `π = Ind_K^Γ ρ`, which agrees with
coinduction since the index is finite. Apply (4.1.1) at `x⁻¹` for `π` and at `y⁻¹` for `ρ`.
Transpose and invert in both algebras to obtain the support subspaces of `ℋ(G, π)` on
`Γ x Γ` and `ℋ(G, ρ)` on `K y K`, respectively. Corollary (4.1.5) to the Hecke algebra
isomorphism (4.1.3) identifies the induced subspace with the direct sum of the inducing
subspaces over `K`-double cosets contained in `Γ x Γ`. All identifications preserve
nonvanishing, so some `y ∈ Γ x Γ` intertwines `ρ` exactly when `x` intertwines `π`.

The source is Bushnell and Kutzko, *The admissible dual of GL(N) via compact open subgroups*
(1993), §4.1, printed pp. 143–146 (PDF pp. 155–158), `bushnell-kutzko-1993-admissible-dual-gln`,
SHA-256 `811693b94c03fcbc2cfe33955bc5a00b0fc0b5645ca343f8cc1a3c6511de9c73`.
