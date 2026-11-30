# Exceptional irreducible middle extensions map to a sheaf of kernel type: the proof

This module proves `Langlands.Henniart.Laumon.ExceptionalKernelMorphismStatement` (module
`Langlands.Correspondence.Laumon.FourierTypesExceptional`) as the theorem

- `Langlands.Henniart.Laumon.exceptionalKernelMorphism : ExceptionalKernelMorphismStatement.{u}`.

For a finite field `k`, a prime `ℓ ≠ char k`, a nontrivial additive character `ψ`, a lisse datum
`D` (a dense open `j : U ↪ 𝔸¹` with a lisse Weil sheaf `F` on `U`) with `F` irreducible lisse,
and `a ∈ k̄` such that `Lψ(a x)|_Ū` is a geometric constituent of `F`, it produces a closed point
datum `P` (in the sense of `FourierPointDatum` in `Langlands.Correspondence.Laumon.FourierTypes`)
and a nonzero morphism of Weil sheaves `j_* F ⟶ π_*(i'^* Lψ(xx') ⊗ q^* E)` on the line. The datum
produced has for `Z` the reduced closed point of `𝔸¹` of parameter `a` and for `E` a constant
twist `ℚ̄_ℓ(b⁻¹)` of the constant sheaf, `b` a Frobenius eigenvalue (step 3 below).

`#print axioms exceptionalKernelMorphism` reports `propext`, `Classical.choice` and
`Quot.sound`.

## Mathematical route

Laumon 1987, (1.4.2), pp. 148–149, describes the middle extension of an irreducible lisse sheaf
with a geometric subquotient `Lψ(x a')` as the induced sheaf from the closed point of parameter
`a'`. The proof here only needs a nonzero morphism, which it builds in four steps.

1. **A geometric quotient** (`exists_epi_linearCharacter`). The geometric sheaf `F̄` surjects onto
   `Lψ(a x)|_Ū`. The dual `F^∨` is irreducible lisse (weil-conjectures'
   `WeilSheaf.IsIrreducibleLisse.dual`) and, through `F ≅ F^∨∨`
   (`WeilSheaf.nonempty_iso_dual_dual`), has the geometric constituent `Lψ⁻¹(a x)|_Ū`
   (`ProEtale.IsAdicLisseSheaf.exists_constituent_of_constituent_dual`, with
   `nonempty_iso_dual_artinSchreier` and the duality comparison of pullbacks
   `ProEtale.isIso_adicUpperStarDualComparison`). An irreducible geometric constituent of an
   irreducible lisse Weil sheaf is a subsheaf of it
   (`WeilSheaf.IsIrreducibleLisse.exists_mono_of_isIrreducibleAdicLocalSystem`), and the
   transpose `F̄ ⟶ (Lψ⁻¹(a x)|_Ū)^∨ ≅ Lψ(a x)|_Ū` of this monomorphism is an epimorphism
   (`ProEtale.IsAdicLisseSheaf.epi_transpose`).

2. **A geometric summand of the kernel sheaf** (`exists_ne_zero_linearCharacter_kernelSheaf`).
   `exists_closedPoint_of_coord` gives the reduced closed point `Z ↪ 𝔸¹` of parameter `a` (the
   vanishing ideal of the image of the `k(a)`-point of coordinate `a`), finite over `k`, with a
   geometric point `s` of `Z` over `k̄` of coordinate `a`. `exists_fourierPointDatum_of_coord`
   builds on it the closed point datum `P` with `X' = Z ×_{𝔸¹} 𝔸²` and `E = ℚ̄_ℓ`. Then
   `π_*(i'^* Lψ(xx') ⊗ q^* ℚ̄_ℓ) ≅ π_*(i'^* Lψ(xx'))`
   (`nonempty_kernelSheaf_iso_of_iso_adicConstant`, through `L ⊗ ℚ̄_ℓ = (L^∨)^∨ ≅ L` for the lisse
   sheaf `L = i'^* Lψ(xx')`). Over `k̄` the finite reduced `Z` becomes a finite disjoint union of points
   (`exists_isIso_sigmaDesc_geometricFiber_of_isFinite`), so the geometric sheaf underlying
   `π_*(i'^* Lψ(xx'))` is the direct sum of the restrictions of `Lψ(xx')` to the lines
   `{b} × 𝔸¹` over the geometric points of `Z`
   (`ProEtale.nonempty_adicLowerStar_iso_biproduct_of_isIso_sigmaDesc`). The summand of `s` is
   the pullback of `Lψ(x)` along multiplication by `a` (`geometricFiberMap_mul_eq_geometricSMul`),
   that is, `Lψ(a x)`
   (`exists_splitMono_lowerStar_fourierKernel`). Restricted to `Ū`, this split monomorphism stays
   nonzero because `Lψ(a x)|_Ū` is nonzero (`exists_ne_zero_of_splitMono`). Composed with step 1,
   it gives a nonzero morphism `φ : F̄ ⟶ (j^* K_P)‾` of geometric sheaves, `K_P` being the kernel
   sheaf of `P`.

3. **A Weil morphism up to a constant twist** (`exists_ne_zero_ihomConstantTwist`). The morphism
   `φ` is a nonzero global section of the geometric sheaf underlying the internal hom Weil sheaf
   `[F, j^* K_P]` (`Mod.ihomRegularIso`, `Mod.transpose`,
   `ProEtale.bijective_globalSectionOfModHom`). The Frobenius endomorphism of the
   finite-dimensional, nonzero space of global sections has an eigenvector, with an eigenvalue
   `b ≠ 0` (the Frobenius is injective). weil-conjectures' `WeilSheaf.homOfGlobalSection` makes
   it a nonzero morphism of Weil sheaves `ℚ̄_ℓ(b) ⟶ [F, j^* K_P]`. Its transpose
   `ihomTranspose` is a nonzero morphism `F ⟶ [ℚ̄_ℓ(b), j^* K_P]`. Here `ihomTranspose` turns a
   morphism `P ⟶ [M, N]` of pro-étale Weil sheaves into `M ⟶ [P, N]`, by `Mod.transpose`. It is
   compatible with the Weil structures by
   `Functor.LaxBraided.whiskerRight_evaluation_comm_of_transpose`, applied to the compatibility of
   the evaluations with the Weil structures (`ProEtaleWeilSheaf.ihom_evaluation_str` and its
   rewritten form `ihomStr_whiskerRight_evaluation`). A transpose of a nonzero morphism is nonzero
   (`ihomTranspose_ne_zero`).

4. **Untwisting and extension to the line** (`exceptionalKernelMorphism`).
   `ihomConstantTwistIso` identifies `[ℚ̄_ℓ(b), M]` with the constant twist `M(b⁻¹)`
   (`ProEtaleWeilSheaf.ihomConstantTwistLeftIso`, `ProEtaleWeilSheaf.ihomAdicConstantIso`).
   `constantTwistKernelSheafIso` identifies `(j^* K_P)(c)` with `j^* K_{P'}`, where `P'` is the
   datum `P` with `E` replaced by `E(c)`. This uses that constant twists commute with pullbacks,
   pushforwards and internal homs out of a fixed sheaf
   (`ProEtaleWeilSheaf.constantTwistCompUpperStarIso`,
   `ProEtaleWeilSheaf.constantTwistCompLowerStarIso`,
   `ProEtaleWeilSheaf.ihomConstantTwistRightIso`, and `WeilSheaf.constantTwistObjIso` between the
   two forms of the twist). With `c = b⁻¹` this gives a nonzero morphism `F ⟶ j^* K_{P'}`. The
   kernel sheaf of a closed point datum with finite reduced `Z` is lisse on the whole line
   (`FourierPointDatum.isLisse_kernelSheaf`, from `WeilSheaf.isLisse_lowerStar_of_isPullback` and
   the square `FourierPointDatum.isPullback_projection` of `X' = Z ×_k 𝔸¹`, proved in the module
   `Langlands.Correspondence.Laumon.FourierTypes.ClosedPoint`). For a lisse `G` on the line
   the unit `G ⟶ j_* j^* G` is an isomorphism, so a nonzero `F ⟶ j^* G` gives a nonzero
   `j_* F ⟶ G` (`exists_ne_zero_directImage_of_ne_zero`).

## The constant-twist isomorphisms

The kernel sheaf of a datum is written through the regular definition `kernelObj π i' q ψ E`,
the pro-étale Weil sheaf `π_* [(i'^* Lψ(xx'))^∨, q^* E]` built from the maps of the datum, with
the tensor product of `WeilSheaf.tensorObj` written as the internal hom out of the dual.
`FourierPointDatum.kernelSheafObjIso` identifies the pro-étale Weil sheaf underlying
`P.kernelSheaf ψ` with `kernelObj P.π P.i' P.q ψ P.sheaf.obj` (by `upperStarObjIso` and
`lowerStarObjIso`, identities between a pullback or pushforward of Weil sheaves and that of its
underlying pro-étale Weil sheaf). `kernelObjConstantTwistIso` and `kernelObjMapIso` move a
constant twist and an isomorphism of `E` through `kernelObj`.
`FourierPointDatum.constantTwistKernelSheafObjIso` combines them for an arbitrary Weil sheaf `E'`
on `Z` with `E(c) ≅ E'` as pro-étale Weil sheaves. Stating these isomorphisms through `kernelObj`,
rather than through the kernel sheaves of two data directly, keeps their kernel type checking
fast.

## Other declarations

- `exists_eq_comp_of_isIso_sigmaDesc`: a `K`-point of a finite disjoint union of copies of
  `Spec K` factors through one of the copies.

## External declarations

The proof uses weil-conjectures (namespace `AlgebraicGeometry`, commit
`a25955cde4f85f67bef3149a6efc3efe20c22132`) as named above, and `FourierPointDatum`,
`FourierPointDatum.kernelSheaf` of `Langlands.Correspondence.Laumon.FourierTypes` and
`FourierPointDatum.isPullback_projection` of
`Langlands.Correspondence.Laumon.FourierTypes.ClosedPoint`.
