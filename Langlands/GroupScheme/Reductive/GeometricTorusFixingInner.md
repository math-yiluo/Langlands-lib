# Geometric automorphisms fixing a maximal torus are inner

The module `Langlands.GroupScheme.Reductive.GeometricTorusFixingInner` proves
`Langlands.GroupScheme.exists_innerIso_of_comp_baseChange_eq`.

## Statement

Let `F` be a field of characteristic zero, `K = AlgebraicClosure F`, and let `G` be a connected
reductive group over `F` with a maximal torus `i : T → G`. Write `G_K` and `i_K` for the base
changes to `K`. If an automorphism `ψ` of `G_K` satisfies `i_K ≫ ψ = i_K`, that is, `ψ` is the
identity on the maximal torus `T_K`, then `ψ = Int(n)` for some rational point `n` of `G_K`
(`GroupScheme.innerIso`).

Over the algebraically closed field `K` this is part of Conrad, *Reductive group schemes*,
Corollary 1.5.3: the kernel of `Aut(G, T) → Aut(R(G, T))` is `T(K)/Z_G(K)`, and an automorphism
that is the identity on `T` acts trivially on the root datum. The Lean statement only asks for
some `n`; it does not assert that `n` lies in `T_K`.

## Proof

1. `Langlands.Endoscopy.LocalDuality.maximalPinning F K T _ G hG i hi` gives Galois pinning data
   over `K` whose torus is `T` and whose inclusion is `i`. Its split pinning `p` (`toSplitPinning`)
   has the inclusion `i_K` of the split maximal torus `T_K`.
2. `adjointQuotientExistence` gives an adjoint quotient `q` of `G_K` with its inner action.
3. The hypothesis says `p.inclusion ≫ ψ = groupHom (Iso.refl T_K).hom ≫ p.inclusion`. So `ψ`
   normalizes the pinned torus and induces the identity on it. The matching root-datum
   automorphism is `1`, which lies in the Weyl group.
   `SplitPinning.exists_adjointPoint_iff_mem_weylGroup` (with `t = Iso.refl` and `δ = 1`) then
   gives a rational point `x` of the adjoint quotient with `hq.innerAction.basePointIso x = ψ`.
4. `IsFppfLocallyInner.of_adjointPoint` shows that `ψ` is fppf-locally inner, and
   `IsFppfLocallyInner.exists_innerIso_of_isAlgClosed` finds a rational point `n` of `G_K` with
   `G_K.innerIso n = ψ`, since `K` is algebraically closed.
