# The kernel form of the orthogonality theorem passes to quotients with a quasi-section

The module proves that the kernel form of Grothendieck's orthogonality theorem,
`NeronModel.OrthogonalityKernel` (module
`Langlands.AbelianScheme.StrictHenselianOrthogonalityKernelStatement`), descends along a
homomorphism of abelian varieties that has a quasi-section. Every abelian variety over an
infinite field is a quotient of a Jacobian (`JacobianQuotientStatement`), and a surjective
homomorphism has a quasi-section (`SurjectiveHomQuasiSectionStatement`), so this reduces the
kernel form for an abelian variety to the kernel form for a Jacobian.

## Main result

`Langlands.AbelianScheme.NeronModel.orthogonalityKernel_of_comp_eq_nsmul`. Let `W` be a
strictly Henselian discrete valuation ring (`HenselianLocalRing W`,
`IsSepClosed (ResidueField W)`) with fraction field `L`, let `C` and `A` be abelian schemes over
`Spec L` with Néron models `NC : NeronModel W L C` and `NA : NeronModel W L A`, and let
`f : C ⟶ A` and `g : A ⟶ C` be homomorphisms with `g ≫ f = n • 𝟙 A` for a natural number
`n > 0`. Then `NC.OrthogonalityKernel` implies `NA.OrthogonalityKernel`.

The same statement, with all data universally quantified at universe `u`, is the `Prop`
`Langlands.AbelianScheme.OrthogonalityKernelQuasiSectionStatement`; the theorem
`Langlands.AbelianScheme.orthogonalityKernelQuasiSection` proves it by applying
`NeronModel.orthogonalityKernel_of_comp_eq_nsmul`.

## Auxiliary results

- `NeronModel.exists_identityComponent`: the geometric special fibre of a Néron model over a
  discrete valuation ring has a relative identity component `i : J ⟶ N.geometricSpecialFibre`
  (`GroupScheme.IsRelativeIdentityComponent`). The geometric special fibre is smooth, as a base
  change of the smooth Néron model, so `GroupScheme.RelativeIdentityComponent.smoothExistence`
  gives a relative identity component as a group object; it is commutative because its
  inclusion into the commutative geometric special fibre is a monomorphism
  (`IsRelativeIdentityComponent.mono_hom`, `GroupScheme.isCommMonObj_of_mono`).
- `OrthogonalityKernelQuasiSection.rationalMap_mem_rationalFixed`: for a homomorphism
  `f : A ⟶ B` of abelian schemes over a scheme `S` and a geometric point `s`, the rational
  Tate map `Tate.PrimeAdic.rationalMap (Over.mk s) p f` sends vectors fixed by the monodromy
  representation of `A` to vectors fixed by that of `B`. This follows from the equivariance
  `Tate.PrimeAdic.rationalMonodromy_map`.
- `OrthogonalityKernelQuasiSection.rationalMap_mem_augmentation`: under the same hypotheses
  it sends the augmentation submodule `⨆ g, LinearMap.range (ρ_A g - 1)` into
  `⨆ g, LinearMap.range (ρ_B g - 1)`. By equivariance, the image of `ρ_A g x - x` is
  `ρ_B g y - y` with `y` the image of `x`, so the image of each range lies in the
  corresponding range (`Submodule.map_iSup`, `iSup_mono`).

## Proof of the main result

Fix the data of `NA.OrthogonalityKernel`: a prime `ℓ` with `IsUnit (ℓ : W)`, a relative
identity component `i : J ⟶ NA.geometricSpecialFibre`, a homomorphism `q : J ⟶ B` to an
abelian scheme over `k = AlgebraicClosure (ResidueField W)`, a geometric point
`s : Spec Ω ⟶ Spec L` and a vector `v` of the fixed subspace `V_A` that lies in the
augmentation submodule `I_A`. Write `sp_A` and `sp_C` for the specialization isomorphisms
`NeronModel.inertiaInvariantTateEquiv` and `V(-)` for rational Tate maps.

1. `NeronModel.exists_identityComponent` gives a relative identity component
   `iC : J_C ⟶ NC.geometricSpecialFibre`. `NeronModel.exists_hom_extension` (module
   `Langlands.AbelianScheme.NeronModelHomExtension`) extends `f` to a homomorphism
   `F : NC.group ⟶ NA.group` of Néron models, and `NeronModel.exists_identityComponent_comp_eq`
   gives `φ : J_C ⟶ J` with `φ ≫ i = iC ≫ F_k`, where `F_k` is the geometric special fibre of
   `F`.
2. Let `u = V(g) v`. By the two auxiliary lemmas, `u` lies in the fixed subspace `V_C` and in
   the augmentation submodule `I_C` of `C`. The hypothesis `NC.OrthogonalityKernel`, applied
   to `iC` and to `φ ≫ q`, gives `V(φ ≫ q) (sp_C u) = 0`.
3. `V(f) u = V(g ≫ f) v = V(n • 𝟙 A) v = n • v`, by `Tate.PrimeAdic.rationalMap_comp`,
   `Tate.PrimeAdic.rationalMap_nsmul` and `Tate.PrimeAdic.rationalMap_id`. The naturality
   theorem `NeronModel.inertiaInvariantTateEquiv_naturality` (module
   `Langlands.AbelianScheme.NeronInertiaTateHomNaturality`), applied to `f`, `F` and `φ`,
   therefore gives `V(φ) (sp_C u) = sp_A (n • v) = n • sp_A v`.
4. Hence `n • V(q) (sp_A v) = V(q) (V(φ) (sp_C u)) = V(φ ≫ q) (sp_C u) = 0`, using
   `GroupScheme.Tate.PrimeAdic.rationalMap_comp`. Since `n > 0`, the scalar `n` is nonzero in
   `ℚ_ℓ`, so `V(q) (sp_A v) = 0`.

## Source

The statement concerns the kernel form of Théorème 2.4 b) of SGA 7 I, Exposé IX
(Grothendieck, *Modèles de Néron et monodromie*, registered transcription
`grothendieck-1972-sga7-i-expose-ix-sections-2-4-transcription`). The descent along a
quasi-section is not taken from that source; it uses only the functoriality of the
specialization isomorphism for homomorphisms of Néron models and the fact that multiplication
by a positive integer is invertible on rational Tate modules.
