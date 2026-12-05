# Proof of the constant base change of the local Fourier transforms

`localFourierConstantBaseChange` proves `LocalFourierConstantBaseChangeStatement`
of `Langlands.Correspondence.Laumon.LocalFourierBaseChange`. This is Laumon
(2.5.2), printed p. 165: the local Fourier transforms commute with finite
constant base change of the target trait inside the fixed geometric
constants. Laumon, *Transformation de Fourier, constantes d'équations
fonctionnelles et conjecture de Weil*, Publ. Math. IHÉS 65 (1987).

Let `k` be a finite field, `ℓ` a prime with `ringChar k ≠ ℓ`, `ψ` an additive
character and `k ⊂ k₁` a finite extension inside `endConstants k`, compatible
with the geometric constants. Put `ψ₁ = ψ ∘ Tr_{k₁/k}`. The weak étaleness
hypothesis is discharged by `strictTraitGenericPointsWeaklyEtale`. The proof
runs as follows.

1. The system `T` of the local Fourier chart is the system `S` of
   `exists_isSystem_chartCone` (`Langlands.Correspondence.Laumon.ChartRationalBaseChange`).
   Its maps and actions of vanishing cycles are transported from the
   specialization cones.
2. For each phase `φ`, the coordinates `p₁` over `k₁` exist by
   `exists_isLocalFourierChangedPlaneMap`
   (`Langlands.Correspondence.Laumon.LocalFourierKernelBaseChange`).
3. For coordinates `p₁` with `IsLocalFourierChangedPlaneMap`, the arithmetic
   Fourier kernels correspond under the change of constants of the plane:
   `L(b^*) W_ψ ≅ W_{ψ₁}` for `b = fourierPlaneBaseChange k k₁`. This is the
   private lemma `nonempty_kernelChangeObjIso_trace`. It applies the lemma
   `nonempty_kernelChangeObjIso` of
   `Langlands.Correspondence.Laumon.FourierFiniteBaseChange` to the
   comparison `artinSchreierTraceBaseChangeIso` of Artin–Schreier sheaves of
   `Langlands.Correspondence.Laumon.ArtinSchreierTraceBaseChange`. The
   comparison is transported along the equality of the two presentations of
   `Spec k₁ ⟶ Spec k` by `CondensedRing.upperStarEqToIso`. The lemma is
   stated for an arbitrary field `k₁` and a character `ψ₁` equal to
   `ψ ∘ Tr_{k₁/k}`, and then applied with `rfl`. This keeps the instance
   terms of both presentations identical, which keeps the kernel check
   short.
4. `isChartRationalBaseChange_of_chartCone`
   (`Langlands.Correspondence.Laumon.ChartRationalBaseChangeMain`) gives
   `IsChartRationalBaseChange` for the local kernel of `C` and the changed
   kernel. It needs a natural isomorphism from the pullback of the local
   kernel to the changed chart to the changed kernel. That isomorphism is
   `extensionKernelPullbackIso` of
   `Langlands.Correspondence.Laumon.LocalFourierKernelChange`. It is applied
   to the cartesian square `isPullback_changedDomain`, the source
   factorization `changedDomain_source`, the coordinates `p₁` over the
   coordinates of the phase (the first clause of
   `IsLocalFourierChangedPlaneMap`) and the isomorphism of step 3, read
   through `schemeUpperStar_obj_obj`. The remaining hypotheses are the clauses
   of `exists_isSystem_chartCone` on the maps and the actions of `S`.

The glue steps use `apply_syntactic` of `Langlands.Tactic.ApplySyntactic`,
which takes the implicit and instance arguments from the goal.
