# Pullback of extension-by-zero kernels along a base change

The coefficients are `Λ = Profinite.padicAlgClRingObj ℓ`. A local Fourier
kernel of `Langlands.Correspondence.Laumon.LocalFourier` is a composite
`D(i_!) ⋙ L(a^*) ⋙ (- ⊗ L(q^*) W) ⋙ D(j_!)`. It extends by zero along an
open immersion `i`, pulls back along `a : U ⟶ T`, tensors on the open `U`
with the pullback of a kernel `W` on a plane along coordinates `q : U ⟶ P`,
and extends by zero along the open immersion `j : U ⟶ X`.

`extensionKernelPullbackIso`: let `π : X₁ ⟶ X` be a map and `U₁ = U ×_X X₁`
a cartesian square with maps `g : U₁ ⟶ U` and `j₁ : U₁ ⟶ X₁`, with `j₁` an
open immersion. Let `a₁ : U₁ ⟶ T` satisfy `g ≫ a = a₁`, let `q₁ : U₁ ⟶ P₁`
be coordinates with `q₁ ≫ b = g ≫ q` for a map of planes `b : P₁ ⟶ P`, and
let `eW : L(b^*) W ≅ W₁`. Then the pullback along `π` of the kernel
construction is isomorphic to `D(i_!) ⋙ L(a₁^*) ⋙ (- ⊗ L(q₁^*) W₁) ⋙ D(j₁_!)`.
It is `kernelPullbackIso` of
`Langlands.Correspondence.Laumon.LocalFourierKernelBaseChange` with:

- the base change of extension by zero `derivedOpenExtensionPullbackIso` for
  the cartesian square;
- the composition isomorphism `leftDerivedUpperStarCompOfEq` for
  `g ≫ a = a₁`;
- the identification `L(g^*) L(q^*) W ≅ L(q₁^*) L(b^*) W ≅ L(q₁^*) W₁` built
  from `leftDerivedUpperStarComp`, `leftDerivedUpperStarCompOfEq` and `eW`.

The statement is written over arbitrary schemes, so it is elaborated once and
then applied to the local Fourier kernels.

`schemeUpperStar_obj_obj`: the underlying complex of the bounded
constructible pullback `schemeUpperStar ℓ g` of `W` is the derived pullback
of the underlying complex of `W`. This holds by `rfl`.
