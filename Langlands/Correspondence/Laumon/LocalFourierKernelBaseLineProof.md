# The local Fourier kernels commute with twisting by a complex from the base

The module `Langlands.Correspondence.Laumon.LocalFourierKernelBaseLineProof` proves
`LocalFourierKernelBaseLineStatement` of
`Langlands.Correspondence.Laumon.VanishingBaseLineReductionStatement`
(theorem `Langlands.Henniart.Laumon.localFourierKernelBaseLine`).

Sources: the statement is the kernel step of the twist compatibility for which
`VanishingBaseLineReductionStatement` cites Laumon (1987), (2.5.2), printed p. 165, SGA 7 XIII
(2.1.1)–(2.1.2) and Henniart (1988), §4.3. In (2.5.2) Laumon notes that the local Fourier
transforms commute with constant field extensions `k → k₁` and that this follows directly from
the definitions. The proof here is of the same kind. The kernel is a composite of extensions by
zero, pullbacks and a tensor product, and each step commutes with twisting by a complex pulled
back from `Spec k`.

## Statement

For a finite field `k`, a prime `ℓ ≠ char k`, a character `ψ`, a phase `φ` and a complex `W₀` on
`Spec k` with coefficients `Λ = Profinite.padicAlgClRingObj ℓ`, there is a natural isomorphism
```
K(C ⊗ W₀|_η) ≅ K(C) ⊗ W₀|_{T ×_k T'}
```
of functors of the complex `C` on the punctured trait `η`. Here `K = localFourierKernel ℓ ψ φ`,
`W₀|_η` is the pullback of `W₀` along `puncturedEndToBase k .zero`, and `W₀|_{T ×_k T'}` is
`chartBaseLine (localFourierChart k) Λ W₀`.

## Notation

`j = puncturedEndToTrait k .zero : η → T`, `i = φ.inclusion k : U_φ → T ×_k T'`,
`p = i ≫ localFourierSource k : U_φ → T` and `b = endTraitBase k : T → Spec k`.
`P = Lκ^*(arithmeticFourierKernel k ℓ ψ).obj` is the Artin–Schreier factor pulled back along
the plane map `κ = φ.planeMap k`. By its definition in `Langlands.Correspondence.Laumon.LocalFourier`,
```
K = D(j_!) ⋙ Lp^* ⋙ tensorRight P ⋙ D(i_!).
```
`D(-_!)`, `L(-)^*`, `⊗` and `tensorRight` are as in
`Langlands.AlgebraicGeometry.ProEtaleTensorRightCommutation`.

## Declarations

All are in the namespace `Langlands.Henniart.Laumon`.

- `puncturedEndToTrait_comp_endTraitBase k e`: `puncturedEndToTrait k e ≫ endTraitBase k =
  puncturedEndToBase k e`: both are `Spec` of `endConstantHom k` followed by the inclusion of
  `endRing k` in its fraction field.
- `LocalFourierPhase.inclusion_comp_chart_comp_base k φ`: the two composites
  `U_φ → T ×_k T' → T' → Spec k` and `U_φ → T ×_k T' → T → Spec k` agree, because
  `T ×_k T'` is the pullback of `endTraitBase k` along itself (`pullback.condition`).
- `localFourierBaseLineDomainIso ℓ φ W₀`: `Lp^*(Lb^* W₀) ≅ Li^*(W₀|_{T ×_k T'})`. Both sides are
  identified with the pullback of `W₀` along the common composite `U_φ → Spec k`, using
  `leftDerivedUpperStarComp` and `leftDerivedUpperStarCompOfEq` of weil-conjectures.
- `localFourierDomainBraidingIso ℓ φ A B`: `(M ⊗ A) ⊗ B ≅ (M ⊗ B) ⊗ A` on `U_φ`, naturally
  in `M`. It is `tensorRightBraidingIso` for the braiding `DerivedCategory.braidedCategory'` of
  weil-conjectures, supplied as a local instance.
- `localFourierKernelBaseLineIso ℓ ψ φ W₀`: the natural isomorphism of the statement.
- `localFourierKernelBaseLine`: the theorem `LocalFourierKernelBaseLineStatement.{u}`.

## Proof

`localFourierKernelBaseLineIso` pastes four commutation isomorphisms with `commIsoComp`, one
for each step of `K`, moving the twist from the input to the output:

1. Extension by zero along `j`:
   `D(j_!)(C ⊗ W₀|_η) ≅ D(j_!) C ⊗ Lb^* W₀`. It is `openImmersionProjectionNatIsoOfIso` (the
   projection formula along `j`), applied after the identification
   `W₀|_η = L(j ≫ b)^* W₀ ≅ Lj^*(Lb^* W₀)` from `puncturedEndToTrait_comp_endTraitBase`.
2. Pullback along `p`:
   `Lp^*(M ⊗ Lb^* W₀) ≅ Lp^* M ⊗ Li^*(W₀|_{T ×_k T'})`. It is
   `leftDerivedUpperStarTensorRightIso`, the monoidal structure of `Lp^*`, combined with
   `localFourierBaseLineDomainIso`.
3. Tensor product with `P`:
   `(M ⊗ Li^*(W₀|_{T ×_k T'})) ⊗ P ≅ (M ⊗ P) ⊗ Li^*(W₀|_{T ×_k T'})`, by
   `localFourierDomainBraidingIso`.
4. Extension by zero along `i`:
   `D(i_!)(M ⊗ Li^*(W₀|_{T ×_k T'})) ≅ D(i_!) M ⊗ W₀|_{T ×_k T'}`, by
   `openImmersionProjectionNatIso`, the projection formula along `i`.

The composite is an isomorphism of functors, so it is natural in `C` without a separate
naturality argument. The source and target of the composite agree with those of the statement
by definition: `localFourierKernel` unfolds to the composite above, and
`chartBaseLine (localFourierChart k) Λ W₀` is `L((localFourierChart k ≫ endTraitBase k)^*) W₀`.

## Remarks

- `DerivedCategory.braidedCategory'` is applied to the category of module objects over
  `condensedRingObj Λ (φ.domain k)` for the coefficient ring `Λ = Profinite.padicAlgClRingObj ℓ`,
  where the instances it requires are found by instance search; it is not an instance itself.
- The proof uses only the standard axioms.
