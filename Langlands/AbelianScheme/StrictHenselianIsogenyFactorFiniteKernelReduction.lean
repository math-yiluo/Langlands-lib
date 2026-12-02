import Langlands.AbelianScheme.StrictHenselianIsogenyFactorFiniteKernelStatement
import Langlands.CommutativeAlgebra.StrictHenselianFiniteSeparableDvrExtensionStatement
import Langlands.AbelianScheme.UnipotentMonodromyDivisibleTorsionStatement
import Langlands.AbelianScheme.NeronDivisibleTorsionSpecializationStatement
import Langlands.AbelianScheme.NeronIsogenyFactorImageDimensionStatement
import Langlands.AbelianScheme.SemiabelianTorsionImageFiniteKernelStatement
import Langlands.AbelianScheme.GeometricSemiabelianReductionDescent
import Langlands.AbelianScheme.NeronModelHomExtension
import Langlands.AbelianScheme.FiniteDvrExtensionResidue
import Langlands.AbelianScheme.NeronTorusRank
import Langlands.AbelianScheme.StructureCohomologyVanishing
import Langlands.AbelianScheme.RationalBaseChange
import Mathlib.AlgebraicGeometry.Noetherian

/-! # The finite-kernel map from five focused statements -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing TopologicalSpace
open Langlands.GroupScheme Langlands.CommutativeAlgebra
open Langlands.AbelianScheme.GeometricSemiabelianDescent

set_option backward.isDefEq.respectTransparency false

namespace Langlands.AbelianScheme

/-- `StrictHenselianIsogenyFactorFiniteKernelStatement` follows from five statements: strict
henselianity of `W'` (`StrictHenselianFiniteSeparableDvrExtensionStatement`), rationality of
`ℓ`-divisible `ℓ`-power torsion under unipotent monodromy
(`UnipotentMonodromyDivisibleTorsionStatement`), the comparison of torsion through the Néron
models (`NeronDivisibleTorsionSpecializationStatement`), the dimension of the special image of the
isogeny-factor endomorphism (`NeronIsogenyFactorImageDimensionStatement`), and the finite-kernel
criterion over an algebraically closed field (`SemiabelianTorsionImageFiniteKernelStatement`). -/
theorem strictHenselianIsogenyFactorFiniteKernel_of_prerequisites
    (h0 : StrictHenselianFiniteSeparableDvrExtensionStatement.{u})
    (hGal : UnipotentMonodromyDivisibleTorsionStatement.{u})
    (hSpec : NeronDivisibleTorsionSpecializationStatement.{u})
    (hDim : NeronIsogenyFactorImageDimensionStatement.{u})
    (hFK : SemiabelianTorsionImageFiniteKernelStatement.{u}) :
    StrictHenselianIsogenyFactorFiniteKernelStatement.{u} := by
  intro W L _ _ _ _ _ _ _ _ A N ℓ _ hℓ hunip J f i n hn hin L' _ _ _ _ W' _ _ _ _ _ _ _ _ _ _
    N' hN' G j hj
  let k := ResidueField W
  let k' := ResidueField W'
  let kb := AlgebraicClosure k
  -- Step 0: `W'` is strictly Henselian.
  obtain ⟨hHens, hSep⟩ := h0 W L L' W'
  -- The residue extension is algebraic.
  let E : FiniteDvrExtension W L :=
    { ring := W'
      localHom := inferInstance
      fractionField := L'
      finite := inferInstance
      mapsCommute := by
        rw [← IsScalarTower.algebraMap_eq, ← IsScalarTower.algebraMap_eq] }
  have halg : Algebra.IsAlgebraic k k' := E.isAlgebraic_residue
  -- An embedding `σ` of an algebraic closure of `k'` into `k̄` over `k`, and its restriction `τ`.
  have : Algebra.IsAlgebraic k (AlgebraicClosure k') :=
    (inferInstance : IsAlgClosure k (AlgebraicClosure k')).isAlgebraic
  let σa : AlgebraicClosure k' →ₐ[k] kb := IsAlgClosed.lift
  let σ : AlgebraicClosure k' →+* kb := σa.toRingHom
  let τ : k' →+* kb := σ.comp (algebraMap k' (AlgebraicClosure k'))
  have hτ : τ.comp (ResidueField.map (algebraMap W W')) = algebraMap k kb := by
    ext x
    change σa (algebraMap k' (AlgebraicClosure k') (algebraMap k k' x)) = _
    rw [← IsScalarTower.algebraMap_apply]
    exact σa.commutes x
  let γ : Spec (.of kb) ⟶ Spec (.of W') :=
    Spec.map (CommRingCat.ofHom τ) ≫ Spec.algebraMap W' k'
  -- Transport the semiabelian identity component of `N'` to `γ`.
  obtain ⟨J'', i'', hi'', ⟨P''⟩⟩ := hN'
  let φ : Spec (.of kb) ⟶ Spec (.of (AlgebraicClosure k')) := Spec.map (CommRingCat.ofHom σ)
  have hφ : φ ≫ geometricSpecialPoint W' = γ := by
    simp only [geometricSpecialPoint, φ, γ, Spec.algebraMap, ← Spec.map_comp]
    rfl
  let β : (CommGroupScheme.baseChange φ).obj N'.geometricSpecialFibre ≅
      (CommGroupScheme.baseChange γ).obj N'.group :=
    (commBaseChangeCompIso _ _ N'.group).symm ≪≫ commBaseChangeEqIso hφ N'.group
  have : Smooth N'.group.X.hom := N'.property.smooth
  have hsmooth : Smooth N'.geometricSpecialFibre.X.hom := by
    change Smooth (pullback.snd N'.group.X.hom (geometricSpecialPoint W'))
    infer_instance
  obtain ⟨H, jH, hjH, -, hconn⟩ :=
    RelativeIdentityComponent.smoothExistence _ N'.geometricSpecialFibre.toGrp hsmooth
  have : GeometricallyConnected H.X.hom := hconn
  have : GeometricallyConnected J''.X.hom := hi''.geometricallyConnected hjH
  let G' := (CommGroupScheme.baseChange φ).obj J''
  let P' : SplitSemiabelianPresentation G' := P''.baseChange φ
  let j' : G' ⟶ (CommGroupScheme.baseChange γ).obj N'.group :=
    (CommGroupScheme.baseChange φ).map i'' ≫ β.hom
  have hj' : IsRelativeIdentityComponent ((CommGroupScheme.baseChange γ).obj N'.group).toGrp
      (CommGroupScheme.groupHom j') :=
    (hi''.baseChange φ).comp_iso (groupIso β)
  -- The endomorphism `ε` of `N'` extending `f ≫ i` and its restriction `ε₀` to `G'`.
  obtain ⟨ε, hε⟩ := NeronModel.exists_hom_extension N' N'
    ((baseChange (Spec.algebraMap L L')).map (f ≫ i))
  obtain ⟨ε₀', hε₀'⟩ := hj'.exists_comp_eq hj'
    (CommGroupScheme.groupHom ((CommGroupScheme.baseChange γ).map ε))
  let ε₀ : G' ⟶ G' := Additive.ofMul ε₀'
  have hε₀ : ε₀ ≫ j' = j' ≫ (CommGroupScheme.baseChange γ).map ε := congrArg Additive.ofMul hε₀'
  -- Step 3: the comparison map and the torsion.
  have hℓL : IsUnit (ℓ : L) := by simpa using hℓ.map (algebraMap W L)
  obtain ⟨ψ, hψ⟩ := hSpec W L A N ℓ hℓ J f i L' W' (hGal L A ℓ hℓL hunip L') N' ε hε τ hτ
    G' j' hj' ⟨P'⟩ ε₀ hε₀ G j hj
  -- Step 2: the dimension of the image of `ε₀`.
  obtain ⟨d, hA⟩ := exists_hasRelativeDimension_of_field A
  have hin' : (baseChange (Spec.algebraMap L L')).map i ≫
      (baseChange (Spec.algebraMap L L')).map f =
        n • 𝟙 ((baseChange (Spec.algebraMap L L')).obj A) := by
    rw [← Functor.map_comp, hin, Functor.map_nsmul, CategoryTheory.Functor.map_id]
  have hε' : AbelianScheme.commHom ((baseChange (Spec.algebraMap L L')).map f ≫
      (baseChange (Spec.algebraMap L L')).map i) ≫ N'.genericIso.hom =
        N'.genericIso.hom ≫
          (CommGroupScheme.baseChange (NeronModelInfra.specGenericFibreInclusion W' L')).map ε := by
    rw [← Functor.map_comp]
    exact hε
  have hdim := hDim W' L' ((baseChange (Spec.algebraMap L L')).obj A)
    ((baseChange (Spec.algebraMap L L')).obj J) ((baseChange (Spec.algebraMap L L')).map f)
    ((baseChange (Spec.algebraMap L L')).map i) n hn hin' d
    (hasRelativeDimension_baseChange A d hA (Spec.algebraMap L L')) N' ε hε' kb τ G' j' hj'
    ⟨P'⟩ ε₀ hε₀
  -- Step 4: the finite kernel.
  let GN := N.geometricSpecialFibre
  have : IsOpenImmersion (CommGroupScheme.groupHom j).hom.hom.left := hj.isOpenImmersion
  have hGNd : SmoothOfRelativeDimension d GN.X.hom :=
    MorphismProperty.pullback_snd (P := @SmoothOfRelativeDimension d)
      N.group.X.hom (geometricSpecialPoint W) (N.smoothOfRelativeDimension hA)
  have hGd : SmoothOfRelativeDimension d G.X.hom := by
    rw [← Over.w (CommGroupScheme.groupHom j).hom.hom]
    simpa only [zero_add] using
      (inferInstance : SmoothOfRelativeDimension (0 + d)
        ((CommGroupScheme.groupHom j).hom.hom.left ≫ GN.X.hom))
  have : LocallyOfFiniteType N.group.X.hom := N.property.locallyOfFiniteType
  have : QuasiCompact N.group.X.hom := N.property.quasiCompact
  have : LocallyOfFiniteType GN.X.hom := by
    change LocallyOfFiniteType (pullback.snd N.group.X.hom (geometricSpecialPoint W))
    infer_instance
  have : QuasiCompact GN.X.hom := by
    change QuasiCompact (pullback.snd N.group.X.hom (geometricSpecialPoint W))
    infer_instance
  have : IsLocallyNoetherian GN.X.left := LocallyOfFiniteType.isLocallyNoetherian GN.X.hom
  have : CompactSpace GN.X.left := QuasiCompact.compactSpace_of_compactSpace GN.X.hom
  have : IsNoetherian GN.X.left := {}
  have : NoetherianSpace G.X.left :=
    (CommGroupScheme.groupHom j).hom.hom.left.isOpenEmbedding.isEmbedding.isInducing.noetherianSpace
  have hGqc : QuasiCompact G.X.hom := inferInstance
  have hℓk : (ℓ : kb) ≠ 0 := by
    simpa using (hℓ.map ((algebraMap k kb).comp (residue W))).ne_zero
  exact ⟨G', ψ, ⟨P'⟩, hFK kb ℓ hℓk G G' d hGd hGqc ⟨P'⟩ ψ ε₀ hψ hdim⟩

end Langlands.AbelianScheme
