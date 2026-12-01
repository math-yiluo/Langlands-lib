# `Pic⁰` of a semistable curve is semiabelian, from the normalization sequence

The module `Langlands/AbelianScheme/SemistablePicardZeroSemiabelianReduction.lean`
derives `Langlands.AbelianScheme.SemistablePicardZeroSemiabelianStatement`
from three statements of the Library, following Bosch, Lütkebohmert and
Raynaud, *Néron Models* (1990), registered as
`bosch-lutkebohmert-raynaud-1990-neron-models`, §9.2, Example 8 and its proof
(printed pp. 246–247, PDF pp. 253–254): for a proper semistable curve `X`
over an algebraically closed field `k` with normalization `π : X̃ ⟶ X`, the
sequence `1 → T → Pic⁰_{X/k} → ∏ᵢ Pic⁰_{X̃ᵢ/k} → 0` is exact with `T` a torus,
so `Pic⁰_{X/k}` is an extension of an abelian variety by a torus.

## Declarations

- `SemistablePicardZeroSemiabelianReductionStatement`: the proposition

  `SemistableNormalizationStatement → NodalPicardKernelStatement →
   NodalPicardLocalLiftStatement → SemistablePicardZeroSemiabelianStatement`

  (all in universe `u`, in the namespace `Langlands.AbelianScheme`), where

  - `SemistableNormalizationStatement`
    (`Langlands/AbelianScheme/SemistableNormalizationStatement.lean`) says
    that a proper semistable curve over an algebraically closed field has a
    `NodalNormalization`;
  - `NodalPicardKernelStatement`
    (`Langlands/AbelianScheme/NodalPicardKernelStatement.lean`) gives, for a
    proper connected curve with a `NodalNormalization`, a split torus `𝔾ₘʳ` and
    a line bundle on `X ×_k 𝔾ₘʳ` describing the line bundles on `X ×_k T`
    whose pullbacks to the components of the normalization come from `T`;
  - `NodalPicardLocalLiftStatement`
    (`Langlands/AbelianScheme/NodalPicardLocalLiftStatement.lean`) says that
    line bundles on the base changes `Cᵢ ×_k T` of the components lift,
    Zariski locally on `T`, to a line bundle on `X ×_k T`.

- `exists_section_of_isAlgClosed`: a nonempty scheme, quasi-compact and
  locally of finite type over an algebraically closed field `K`, has a
  `K`-rational point.
- `NodalPicardData.exists_opens_section`: under
  `NodalPicardLocalLiftStatement`, the normalization map has a section over an
  open neighbourhood of every point of the product of the Jacobians, in the
  form used by `GroupScheme.smooth_of_local_sections`.
- `NodalPicardData.splitSemiabelianPresentation`: under
  `NodalPicardLocalLiftStatement`, a `SplitSemiabelianPresentation` of the
  identity component `P` of a `NodalPicardData`: torus rank `r`, quotient the
  product of the Jacobians, quotient map the normalization map, which is smooth
  and surjective, and the isomorphism `torusIso` of the split torus with its
  kernel.
- `semistablePicardZeroSemiabelianReduction`: a proof of
  `SemistablePicardZeroSemiabelianReductionStatement`.

The module proves the implication only; it does not prove the three
hypotheses.

## Proof

Assume the three statements, and let `k`, `p : X ⟶ Spec k` proper with
`IsSemistableCurveOverField p`, and `P` with `IsPicardIdentityComponent p P`
be given; the latter supplies the Picard scheme `Q`, its representation `e`
with `IsPicardMul p e`, and `i : P ⟶ Q` with
`IsRelativeIdentityComponent Q.toGrp (groupHom i)`.

1. `SemistableNormalizationStatement` gives `D : NodalNormalization p`.
   `IsSemistableCurveOverField p` includes that `X` is reduced and connected,
   so `NodalPicardKernelStatement` gives `r`, `𝓛` and its four properties.
2. Rational points: `X` is nonempty (connected) and quasi-compact and locally
   of finite type over `k` (proper), so `exists_section_of_isAlgClosed` gives
   `σ`; its proof takes a closed point (`IsClosed.exists_closed_singleton` in
   the compact T₀ space `X`) and Mathlib's `pointOfClosedPoint`. Each
   component `Cⱼ` is nonempty because its structure morphism has
   geometrically connected fibres and `Spec k` has one point
   (`GeometricallyConnected.connectedSpace_of_subsingleton`), which gives
   `σC j`.
3. The condition `𝒪_T ≅ p_{T,*} 𝒪_{X_T}` for all `T` is the package theorem
   `isIso_pushforwardUnitMap_pullback_snd`, with `H⁰(X, 𝒪_X) = k` from the
   instance `GlobalSectionsBijective.of_isAlgClosed` (proper, reduced and
   connected over an algebraically closed field). For the components it uses
   the instance `GlobalSectionsBijective.of_geometricallyConnected` (proper,
   geometrically connected, and geometrically reduced because smooth).
4. Jacobians: `exists_isCurveJacobianPair (D.c j)` gives an abelian scheme
   `J j` with a representation of `Pic⁰_{Cⱼ/k}` satisfying `IsPicardZeroMul`.
5. These data form a `NodalPicardData p`, and the required identity component
   is `P` itself with `i = 𝟙 P`
   (`RelativeIdentityComponent.isRelativeIdentityComponent_id`), with the
   presentation `splitSemiabelianPresentation`.

In `splitSemiabelianPresentation`, smoothness of the normalization map is
`GroupScheme.smooth_of_local_sections`, from the smooth kernel
(`NodalPicardData.smooth_kernel`) and the local sections; surjectivity is
`GroupScheme.surjective_of_local_sections`. The local sections of
`NodalPicardData.exists_local_section` are defined on schemes `V` with an
open immersion `f : V ⟶ ∏ⱼ J j`; `exists_opens_section` transports them to
the open `f.opensRange` through `f.isoOpensRange`.

## Relation to the sources

BLR §9.2, Example 8 states the exact sequence for a proper curve `X` over an
algebraically closed field whose singularities are ordinary double points,
with `T` the torus of rank `rk H¹` of the dual graph. The module follows that
proof: the kernel of `π^*` is described by `NodalPicardKernelStatement` (BLR's
computation with the sheaf `π_* 𝒪_X̃^* / 𝒪_X^*`), and the surjectivity of
`π^*` comes from `NodalPicardLocalLiftStatement` (the local form of BLR's
epimorphism argument). The group-scheme part (the map on the identity
component, the identification of the kernel with a split torus, smoothness and
surjectivity) is carried out in the modules `NodalPicardNormalizationMap`,
`NodalPicardTorusKernel` and `NodalPicardLocalSections`. Over an
algebraically closed field every torus is split, which is why the target
statement can ask for a split torus.
