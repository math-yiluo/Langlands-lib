import Langlands.BruhatTits.IntegralModels.MinimalCongruentIntersections
import Langlands.BruhatTits.IntegralModels.RootDepthKernel
import Langlands.BruhatTits.IntegralModels.RootModelPresentationIso
import Langlands.Geometry.Building.TorusFiltration.KernelImage
import Langlands.GroupScheme.IntegralModel.SpecialFibreKernelIso

/-! # Special-fibre kernels between the factor models of `G(K)ᵐᶜ_{x,r}`

For depths `r ≤ s`, take smooth factor models of the ordered open cell at depths `r` and `s`
(models of the torus whose integral points map onto the images of `T(K)ᵐᶜ_r` and `T(K)ᵐᶜ_s`,
or models of a root group whose integral points map onto the root blocks at depths `r` and
`s`). The special-fibre kernel of a homomorphism between them extending the identity is
smooth, connected and unipotent. For the torus this is deduced from the hypothesis
`MinimalCongruentKernelImageStatement` (KP Proposition B.10.15), for a root whose double is
not a root from `unramifiedRootDepthKernel` (KP Lemma C.5.3), and for a multipliable root it
is the hypothesis `MultipliableRootBlockKernelStatement`.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal
open Langlands.GroupScheme Langlands.Geometry.Building Langlands.LocalGalois.Separable

namespace Langlands.BruhatTits.IntegralModels

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {H : GroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))} [IsAffineHom H.X.hom]

/-- Between smooth models with the same integral points, the special-fibre kernel of a
homomorphism extending the identity is trivial, hence smooth, connected and unipotent. -/
theorem specialFibreKernel_properties_of_integralPoints_eq
    {G : GroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))}
    (N N' : IntegralModel (fixedFieldIntegers F) (inertiaFixedField F) G)
    (hN : N.IsSmooth) (h : N'.integralPoints = N.integralPoints) (f : N'.Hom N (𝟙 G)) :
    Smooth (kernel f.specialFibreMap).X.hom ∧
      ConnectedSpace (kernel f.specialFibreMap).X.left ∧
        IsUnipotent (kernel f.specialFibreMap) := by
  have hext := IntegralModel.fixedField_hasSmoothHomExtension IntegralModel.smoothHomExtension F
  obtain ⟨g⟩ := hext _ _ (𝟙 G) N N' hN fun t ht => by
    simp only [rationalPoints.map_apply, Grp.id_hom_hom, Category.comp_id]
    rw [h]
    exact ht
  let e := IntegralModel.Iso.ofHoms (f := CategoryTheory.Iso.refl G) f g
  have hφ : f.hom = e.iso.hom := f.hom_eq e.toHom
  have : IsIso f.hom := by
    rw [hφ]
    infer_instance
  have : IsIso f.specialFibreMap :=
    (GroupScheme.baseChange (IntegralModel.residueBaseMap (fixedFieldIntegers F))).map_isIso
      f.hom
  refine ⟨(smooth_isAffineHom_kernel_of_isIso f.specialFibreMap).1,
    connectedSpace_kernel_of_isIso f.specialFibreMap, ?_⟩
  exact isUnipotent_trivial.of_iso
    (asIso (CategoryTheory.Limits.pullback.snd f.specialFibreMap
      (kernelUnit N.specialFibre)))

set_option maxHeartbeats 1600000 in
/-- **The torus factor.** Given KP Proposition B.10.15, for `r ≤ s` and smooth models `N`,
`N'` of the torus of `E` whose integral points map onto the images of `T(K)ᵐᶜ_r` and
`T(K)ᵐᶜ_s`, every homomorphism `N' → N` extending the identity has smooth, connected,
unipotent special-fibre kernel. -/
theorem minimalCongruentTorusFactor_kernel_properties
    (hker : MinimalCongruentKernelImageStatement.{u})
    (B : MaximalUnramified.BuildingData F H) (hT : IsTorus B.centralizer.Z)
    {E : UnramifiedZeroDatum F H} (hrep : (torusCentralizer B.i).IsRepresentedBy E.i)
    {r s : ℝ≥0} (hrs : r ≤ s)
    (N N' : IntegralModel (fixedFieldIntegers F) (inertiaFixedField F) E.T.toGrp)
    (hN : N.IsSmooth) (hN' : N'.IsSmooth)
    (hpts : N.integralPoints.map (rationalPoints.map E.i) =
      B.torusImageWith (B.minimalCongruentTorusFiltration hT) r)
    (hpts' : N'.integralPoints.map (rationalPoints.map E.i) =
      B.torusImageWith (B.minimalCongruentTorusFiltration hT) s)
    (f : N'.Hom N (𝟙 E.T.toGrp)) :
    Smooth (kernel f.specialFibreMap).X.hom ∧
      ConnectedSpace (kernel f.specialFibreMap).X.left ∧
        IsUnipotent (kernel f.specialFibreMap) := by
  have hext := IntegralModel.fixedField_hasSmoothHomExtension IntegralModel.smoothHomExtension F
  let e : E.T.toGrp ≅ B.centralizer.Z :=
    hrep.isoOfIsRepresentedBy B.centralizer.isRepresentedBy
  have he : e.hom ≫ B.centralizer.j = E.i :=
    SubgroupFunctor.IsRepresentedBy.isoOfIsRepresentedBy_hom_comp
      hrep B.centralizer.isRepresentedBy
  have hj : Function.Injective (rationalPoints.map B.centralizer.j) := by
    intro z w hzw
    have : Mono B.centralizer.j.hom.hom := B.centralizer.isRepresentedBy.1
    exact (cancel_mono B.centralizer.j.hom.hom).mp hzw
  have hcomp : (rationalPoints.map B.centralizer.j).comp (rationalPoints.map e.hom) =
      rationalPoints.map E.i := by
    apply MonoidHom.ext
    intro z
    simpa only [MonoidHom.comp_apply, rationalPoints.map_apply, Grp.comp_hom_hom,
      Category.assoc] using congrArg (fun q : E.T.toGrp ⟶ H => z ≫ q.hom.hom) he
  have hret : ∀ (P : IntegralModel (fixedFieldIntegers F) (inertiaFixedField F) E.T.toGrp)
      (t : ℝ≥0), P.integralPoints.map (rationalPoints.map E.i) =
        B.torusImageWith (B.minimalCongruentTorusFiltration hT) t →
      (P.retarget e).integralPoints = B.minimalCongruentTorusFiltration hT t := by
    intro P t hP
    rw [IntegralModel.retarget_integralPoints]
    apply Subgroup.map_injective hj
    rw [Subgroup.map_map, hcomp, hP]
    rfl
  rcases eq_or_lt_of_le hrs with rfl | hlt
  · have hE : Function.Injective (rationalPoints.map E.i) := fun y z h =>
      hrep.1.right_cancellation y z h
    exact specialFibreKernel_properties_of_integralPoints_eq N N' hN
      (Subgroup.map_injective hE (hpts'.trans hpts.symm)) f
  · let Z := B.centralizerTorus hT
    let Qr := (minimalCongruentModel F Z hT r).val
    let Qs := (minimalCongruentModel F Z hT s).val
    have hQr : Qr.integralPoints = B.minimalCongruentTorusFiltration hT r :=
      (minimalCongruentModel F Z hT r).property.2.2
    have hQs : Qs.integralPoints = B.minimalCongruentTorusFiltration hT s :=
      (minimalCongruentModel F Z hT s).property.2.2
    have hNr := hret N r hpts
    have hNs := hret N' s hpts'
    have hid : ∀ g : rationalPoints B.centralizer.Z,
        rationalPoints.map (𝟙 B.centralizer.Z) g = g := by
      intro g
      simp only [rationalPoints.map_apply, Grp.id_hom_hom, Category.comp_id]
    obtain ⟨a₁⟩ := hext _ _ (𝟙 B.centralizer.Z) (N'.retarget e) Qs hN' fun t ht => by
      rw [hid, hQs, ← hNs]
      exact ht
    obtain ⟨a₂⟩ := hext _ _ (𝟙 B.centralizer.Z) Qs (N'.retarget e)
      (minimalCongruentModel F Z hT s).property.1 fun t ht => by
        rw [hid, hNs, ← hQs]
        exact ht
    obtain ⟨b₁⟩ := hext _ _ (𝟙 B.centralizer.Z) (N.retarget e) Qr hN fun t ht => by
      rw [hid, hQr, ← hNr]
      exact ht
    obtain ⟨b₂⟩ := hext _ _ (𝟙 B.centralizer.Z) Qr (N.retarget e)
      (minimalCongruentModel F Z hT r).property.1 fun t ht => by
        rw [hid, hNr, ← hQr]
        exact ht
    let f' : (N'.retarget e).Hom (N.retarget e) (𝟙 B.centralizer.Z) :=
      { hom := f.hom
        generic_comm := by
          change _ ≫ (N.genericIso.hom ≫ e.hom) = (N'.genericIso.hom ≫ e.hom) ≫ 𝟙 _
          rw [← Category.assoc, f.generic_comm]
          simp }
    have h := hker F Z hT r s hlt
    exact IntegralModel.Iso.specialFibreKernel_properties
      (IntegralModel.Iso.ofHoms (f := CategoryTheory.Iso.refl B.centralizer.Z) a₁ a₂)
      (IntegralModel.Iso.ofHoms (f := CategoryTheory.Iso.refl B.centralizer.Z) b₁ b₂)
      f' (minimalCongruentModelHom F Z hT hlt.le) ⟨h.1, h.2.1, h.2.2.1⟩

section Family

variable {B : MaximalUnramified.BuildingData F H} (hT : IsTorus B.centralizer.Z)
  {E : UnramifiedZeroDatum F H} (hrep : (torusCentralizer B.i).IsRepresentedBy E.i)
  {x : B.Apartment} {N₀ : IntegralModel (fixedFieldIntegers F) (inertiaFixedField F) H}
  (A : TorusRootModelFamilyData B E x {x} N₀)

/-- The special-fibre kernel of a homomorphism of models of a group over `K` is affine. -/
theorem specialFibreKernel_isAffineHom
    {G : GroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))}
    {N N' : IntegralModel (fixedFieldIntegers F) (inertiaFixedField F) G}
    (f : N'.Hom N (𝟙 G)) : IsAffineHom (kernel f.specialFibreMap).X.hom := by
  have : IsAffineHom N.specialFibre.X.hom := by
    change IsAffineHom (CategoryTheory.Limits.pullback.snd
      N.group.X.hom (IntegralModel.residueBaseMap (fixedFieldIntegers F)))
    exact MorphismProperty.pullback_snd _ _ N.affine
  have : IsAffineHom N'.specialFibre.X.hom := by
    change IsAffineHom (CategoryTheory.Limits.pullback.snd
      N'.group.X.hom (IntegralModel.residueBaseMap (fixedFieldIntegers F)))
    exact MorphismProperty.pullback_snd _ _ N'.affine
  rw [← Over.w (kernelι f.specialFibreMap).hom.hom]
  infer_instance

include hrep in
set_option maxHeartbeats 1600000 in
/-- **Factor kernels.** Given KP Proposition B.10.15 for the torus and the kernel statement for
multipliable root blocks, for `r ≤ s` and smooth models of a factor group of the family with
geometrically connected fibres whose integral points map onto the factor sets at depths `r`
and `s`, every homomorphism extending the identity has smooth, affine, connected, unipotent
special-fibre kernel. -/
theorem TorusRootModelFamilyData.minimalCongruentFactor_kernel_properties
    (hker : MinimalCongruentKernelImageStatement.{u})
    (hmultK : MultipliableRootBlockKernelStatement.{u})
    (o : Option (relativeRoots B.i)) {r s : ℝ≥0} (hrs : r ≤ s)
    (N N' : IntegralModel (fixedFieldIntegers F) (inertiaFixedField F) (A.genericGroup o))
    (hN : N.IsSmooth) (hN' : N'.IsSmooth)
    (hNc : N.HasGeometricallyConnectedFibres) (hNc' : N'.HasGeometricallyConnectedFibres)
    (hpts : ((N.integralPoints.map (rationalPoints.map (A.genericMap o)) :
        Subgroup (rationalPoints H)) : Set (rationalPoints H)) =
      B.minimalCongruentFactorSet hT x r o)
    (hpts' : ((N'.integralPoints.map (rationalPoints.map (A.genericMap o)) :
        Subgroup (rationalPoints H)) : Set (rationalPoints H)) =
      B.minimalCongruentFactorSet hT x s o)
    (f : N'.Hom N (𝟙 (A.genericGroup o))) :
    Smooth (kernel f.specialFibreMap).X.hom ∧
      IsAffineHom (kernel f.specialFibreMap).X.hom ∧
        ConnectedSpace (kernel f.specialFibreMap).X.left ∧
          IsUnipotent (kernel f.specialFibreMap) := by
  have haff := specialFibreKernel_isAffineHom f
  suffices h : Smooth (kernel f.specialFibreMap).X.hom ∧
      ConnectedSpace (kernel f.specialFibreMap).X.left ∧
        IsUnipotent (kernel f.specialFibreMap) from ⟨h.1, haff, h.2.1, h.2.2⟩
  cases o with
  | none =>
    exact minimalCongruentTorusFactor_kernel_properties hker B hT hrep hrs N N' hN hN'
      (SetLike.coe_injective hpts) (SetLike.coe_injective hpts') f
  | some a =>
    have : IsAffineHom (A.rootModel a).rootGroup.X.hom :=
      (A.rootModel a).isAffineHom_rootGroup
    by_cases h2 : 2 • (a : characterLattice B.S) ∈ relativeRoots B.i
    · exact hmultK F H B x a h2 (A.rootModel a).rootGroup (A.rootModel a).inclusion
        (A.rootModel a).isRootSubgroup r s hrs N N' hN hN' hpts hpts' f
    · rw [minimalCongruentFactorSet_some_of_not_mem B hT x r a h2] at hpts
      rw [minimalCongruentFactorSet_some_of_not_mem B hT x s a h2] at hpts'
      let U : RootFiltrationModelData (fixedFieldIntegers F) (inertiaFixedField F)
          B.apartment x a (r : ℝ) :=
        { rootGroup := (A.rootModel a).rootGroup
          inclusion := (A.rootModel a).inclusion
          isRootSubgroup := (A.rootModel a).isRootSubgroup
          model := N
          smooth := hN
          geometricallyConnected := hNc
          integralPoints_eq := SetLike.coe_injective hpts }
      let V : RootFiltrationModelData (fixedFieldIntegers F) (inertiaFixedField F)
          B.apartment x a (s : ℝ) :=
        { rootGroup := (A.rootModel a).rootGroup
          inclusion := (A.rootModel a).inclusion
          isRootSubgroup := (A.rootModel a).isRootSubgroup
          model := N'
          smooth := hN'
          geometricallyConnected := hNc'
          integralPoints_eq := SetLike.coe_injective hpts' }
      exact unramifiedRootDepthKernel F H B x a r s (NNReal.coe_le_coe.mpr hrs) U V (𝟙 _)
        (Category.id_comp _) f

end Family

end Langlands.BruhatTits.IntegralModels
