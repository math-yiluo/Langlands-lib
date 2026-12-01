import Langlands.Geometry.Building.KPMoyPrasadUnramifiedUnipotentProof
import Langlands.BruhatTits.IntegralModels.MinimalCongruentFactorKernels
import Langlands.BruhatTits.IntegralModels.MultipliableRootBlockKernels
import Langlands.Geometry.Building.TorusFiltration.KernelImageProof
import Langlands.GroupScheme.IntegralModel.SpecialFibreKernelOpenContainment
import Langlands.GroupScheme.IntegralModel.SpecialFibreKernelOrderedCell
import Langlands.GroupScheme.KernelOrderedProductChart
import Langlands.GroupScheme.UnipotentClosedSubgroupProof

/-! # KP Proposition 8.5.18 at constant depths over the maximal unramified integers

For `r ≤ s` and smooth models `M`, `M'` of `H` with `M(𝒪) = G(K)ᵐᶜ_{x,r}` and
`M'(𝒪) = G(K)ᵐᶜ_{x,s}`, the special-fibre kernel of a homomorphism `M' → M` extending the
identity is smooth, connected and unipotent. For `r = s` the homomorphism is an isomorphism.
For `r < s` the kernel lies in the special fibre of the ordered open cell of `M'`, the cell
comparison identifies it with the product of the kernels between the factor models, which are
smooth and connected, and it is a closed subgroup of the unipotent special fibre of `M'`.
`unramifiedMoyPrasadKernel_of_blocks` takes as hypotheses KP Proposition B.10.15 for the torus
(`MinimalCongruentKernelImageStatement`) and the block models of multipliable roots with their
kernels (`MultipliableRootBlockModelStatement`, `MultipliableRootBlockKernelStatement`);
`unramifiedMoyPrasadKernel` applies it to their proofs.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal
open Langlands.GroupScheme Langlands.LocalGalois.Separable
open Langlands.BruhatTits.IntegralModels

set_option backward.isDefEq.respectTransparency false

namespace Langlands.Geometry.Building

set_option maxHeartbeats 3200000 in
/-- **KP Proposition 8.5.18 at constant depths, given the torus kernel theorem and the
multipliable root blocks.** -/
theorem unramifiedMoyPrasadKernel_of_blocks
    (hmult : MultipliableRootBlockModelStatement.{u})
    (hmultK : MultipliableRootBlockKernelStatement.{u})
    (hker : MinimalCongruentKernelImageStatement.{u}) :
    UnramifiedMoyPrasadKernelStatement.{u} := by
  intro F _ _ _ _ H _ B hT x r s hrs M M' hM hM' hpts hpts' ψ
  classical
  rcases eq_or_lt_of_le hrs with rfl | hlt
  · exact specialFibreKernel_properties_of_integralPoints_eq M M' hM (hpts'.trans hpts.symm) ψ
  have hs : 0 < s := lt_of_le_of_lt (zero_le : (0 : ℝ≥0) ≤ r) hlt
  obtain ⟨hdvr, hhens, hsep⟩ := fixedFieldIntegers_strictHenselian F
  let := hdvr
  let := hhens
  let := hsep
  have : IsAlgClosed (IsLocalRing.ResidueField (fixedFieldIntegers F)) :=
    (fixedFieldResidueIsAlgClosure F).isAlgClosed
  have hext := IntegralModel.fixedField_hasSmoothHomExtension IntegralModel.smoothHomExtension F
  obtain ⟨E, hrep, N₀, -, hN₀pts, A, hA⟩ := exists_minimalCongruentDepthZeroCell B hT x
  have : Smooth H.X.hom := B.isConnectedReductive.smooth
  obtain ⟨ν, hν⟩ := B.isMaximalSplitTorus.1.1.exists_genericCocharacter B.i
  obtain ⟨nneg, aneg, hanegi, haneg⟩ :=
    B.exists_indivisiblePositiveRoots_injective_enumeration (-ν)
  obtain ⟨npos, apos, haposi, hapos⟩ :=
    B.exists_indivisiblePositiveRoots_injective_enumeration ν
  have hcell := hA ν hν nneg npos aneg apos hanegi haneg haposi hapos
  obtain ⟨N, φ, hN, hopen⟩ := A.exists_minimalCongruentCell hT hrep hmult hN₀pts ν hν aneg apos
    haneg hapos hcell r M hM hpts
  obtain ⟨N', φ', hN', hopen'⟩ := A.exists_minimalCongruentCell hT hrep hmult hN₀pts ν hν
    aneg apos haneg hapos hcell s M' hM' hpts'
  have hid : ∀ {G : GroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))}
      (g : rationalPoints G), rationalPoints.map (𝟙 G) g = g := by
    intro G g
    simp only [rationalPoints.map_apply, Grp.id_hom_hom, Category.comp_id]
  -- the comparison homomorphisms between the factor models
  have hfex : ∀ j, Nonempty ((N' j).Hom (N j)
      (𝟙 (A.genericGroup (TorusRootModelFamilyData.orderedIntegralIndex aneg apos j)))) := by
    intro j
    refine hext _ _ (𝟙 _) (N' j) (N j) (hN' j).1 fun t ht => ?_
    rw [hid]
    have h1 : rationalPoints.map
        (A.genericMap (TorusRootModelFamilyData.orderedIntegralIndex aneg apos j)) t ∈
          B.minimalCongruentFactorSet hT x r
            (TorusRootModelFamilyData.orderedIntegralIndex aneg apos j) := by
      refine minimalCongruentFactorSet_antitone B hT x hrs _ ?_
      rw [← (hN' j).2.2.1]
      exact ⟨t, ht, rfl⟩
    rw [← (hN j).2.2.1] at h1
    obtain ⟨t', ht', heq⟩ := h1
    rw [← A.genericMap_injective hrep _ heq]
    exact ht'
  let f := fun j => (hfex j).some
  have hcomm : ∀ j, (φ' j).hom ≫ ψ.hom = (f j).hom ≫ (φ j).hom := by
    intro j
    symm
    apply IntegralModel.hom_eq_of_generic
    apply (cancel_mono M.genericIso.hom).mp
    simp only [CategoryTheory.Functor.map_comp, Category.assoc, (φ j).generic_comm,
      ψ.generic_comm, Category.comp_id, (φ' j).generic_comm]
    rw [← Category.assoc, (f j).generic_comm, Category.comp_id]
  -- the cells are monomorphisms
  let c := RelativeRoot.orderedMultiplication fun j => (φ j).hom
  let c' := RelativeRoot.orderedMultiplication fun j => (φ' j).hom
  have : IsOpenImmersion c.left := hopen
  have : IsOpenImmersion c'.left := hopen'
  have : Mono c := Over.mono_of_mono_left _
  have : Mono c' := Over.mono_of_mono_left _
  -- factorization of the points of `M'` through the factors at depth `s`
  have hfac : ∀ h : Fin (nneg + (npos + 1)) → rationalPoints H,
      (∀ i, h i ∈ (N i).integralPoints.map (rationalPoints.map
        (A.genericMap (TorusRootModelFamilyData.orderedIntegralIndex aneg apos i)))) →
      (List.ofFn h).prod ∈ M'.integralPoints →
      ∀ i, h i ∈ (N' i).integralPoints.map (rationalPoints.map
        (A.genericMap (TorusRootModelFamilyData.orderedIntegralIndex aneg apos i))) := by
    intro h hh hprod i
    rw [hpts'] at hprod
    obtain ⟨p, hp, hpprod⟩ := B.minimalCongruentMoyPrasad_exists_orderedFactors hT x s hs ν hν
      aneg apos haneg hapos hprod
    have hpr : ∀ i, p i ∈ (N i).integralPoints.map (rationalPoints.map
        (A.genericMap (TorusRootModelFamilyData.orderedIntegralIndex aneg apos i))) := by
      intro i
      have h1 := minimalCongruentFactorSet_antitone B hT x hrs _ (hp i)
      rw [← (hN i).2.2.1] at h1
      exact h1
    choose z hz using fun i => Subgroup.mem_map.mp (hh i)
    choose w hw using fun i => Subgroup.mem_map.mp (hpr i)
    have hz' : ∀ i, rationalPoints.map
        (A.genericMap (TorusRootModelFamilyData.orderedIntegralIndex aneg apos i))
        ((N i).integralPointMap (Classical.choose (hz i).1)) = h i := by
      intro i
      rw [Classical.choose_spec (hz i).1]
      exact (hz i).2
    have hw' : ∀ i, rationalPoints.map
        (A.genericMap (TorusRootModelFamilyData.orderedIntegralIndex aneg apos i))
        ((N i).integralPointMap (Classical.choose (hw i).1)) = p i := by
      intro i
      rw [Classical.choose_spec (hw i).1]
      exact (hw i).2
    let zz := fun i => Classical.choose (hz i).1
    let ww := fun i => Classical.choose (hw i).1
    have hcw : (RelativeRoot.finiteProductPointsEquiv (fun i => (N i).group) _).symm zz ≫ c =
        (RelativeRoot.finiteProductPointsEquiv (fun i => (N i).group) _).symm ww ≫ c := by
      apply M.integralPointMap_injective
      rw [RelativeRoot.finiteProductPointsEquiv_symm_orderedMultiplication,
        RelativeRoot.finiteProductPointsEquiv_symm_orderedMultiplication,
        IntegralModel.integralPointMap_orderedPoints φ zz,
        IntegralModel.integralPointMap_orderedPoints φ ww]
      have hl1 : (List.ofFn fun i => rationalPoints.map
          (A.genericMap (TorusRootModelFamilyData.orderedIntegralIndex aneg apos i))
          ((N i).integralPointMap (zz i))) = List.ofFn h := congrArg List.ofFn (funext hz')
      have hl2 : (List.ofFn fun i => rationalPoints.map
          (A.genericMap (TorusRootModelFamilyData.orderedIntegralIndex aneg apos i))
          ((N i).integralPointMap (ww i))) = List.ofFn p := congrArg List.ofFn (funext hw')
      rw [hl1, hl2, hpprod]
    have hzw : zz = ww :=
      (RelativeRoot.finiteProductPointsEquiv (fun i => (N i).group) _).symm.injective
        ((cancel_mono c).mp hcw)
    have hhp : h i = p i := by
      rw [← hz' i, ← hw' i]
      change rationalPoints.map _ ((N i).integralPointMap (zz i)) =
        rationalPoints.map _ ((N i).integralPointMap (ww i))
      rw [hzw]
    rw [hhp]
    have h1 := hp i
    rw [← (hN' i).2.2.1] at h1
    exact h1
  -- the full special-fibre kernel lies in the special fibre of the cell of `M'`
  have hrange : ∀ y : M'.integralSections, M.reduction (rationalPoints.map ψ.hom y) = 1 →
      y.left (IsLocalRing.closedPoint (fixedFieldIntegers F)) ∈ Set.range c'.left :=
    fun y hy => IntegralModel.closedPoint_mem_range_orderedMultiplication ψ φ φ' hfac y hy
  obtain ⟨l, hl⟩ := ψ.exists_specialFibreKernel_lift hM' c' hrange
  -- smoothness and connectedness from the factor kernels
  have hk := fun j => A.minimalCongruentFactor_kernel_properties hT hrep hker hmultK
    (TorusRootModelFamilyData.orderedIntegralIndex aneg apos j) hrs (N j) (N' j)
    (hN j).1 (hN' j).1 (hN j).2.1 (hN' j).2.1 (hN j).2.2.1 (hN' j).2.2.1 (f j)
  have hsc := RelativeRoot.smooth_connected_orderedMultiplicationKernel_baseChange
    (IntegralModel.residueBaseMap (fixedFieldIntegers F)) (fun j => (φ' j).hom)
    (fun j => (φ j).hom) ψ.hom (fun j => (f j).hom) hcomm l hl
    (fun j => ⟨(hk j).1, (hk j).2.1, (hk j).2.2.1⟩)
  -- unipotence from the unipotent special fibre of `M'`
  have hU' : IsUnipotent M'.specialFibre :=
    unramifiedMoyPrasadUnipotentFibre_of_multipliableBlocks hmult F H B hT x s M' hs hM' hpts'
  have : Smooth M'.group.X.hom := hM'
  have : IsAffineHom M'.specialFibre.X.hom := by
    change IsAffineHom (CategoryTheory.Limits.pullback.snd
      M'.group.X.hom (IntegralModel.residueBaseMap (fixedFieldIntegers F)))
    exact MorphismProperty.pullback_snd _ _ M'.affine
  have : LocallyOfFiniteType M'.specialFibre.X.hom := by
    change LocallyOfFiniteType (CategoryTheory.Limits.pullback.snd
      M'.group.X.hom (IntegralModel.residueBaseMap (fixedFieldIntegers F)))
    infer_instance
  have : IsAffineHom M.specialFibre.X.hom := by
    change IsAffineHom (CategoryTheory.Limits.pullback.snd
      M.group.X.hom (IntegralModel.residueBaseMap (fixedFieldIntegers F)))
    exact MorphismProperty.pullback_snd _ _ M.affine
  have hcl : IsClosedSubgroup (kernelι ψ.specialFibreMap) :=
    inferInstanceAs (IsClosedImmersion (kernelι ψ.specialFibreMap).hom.hom.left)
  exact ⟨hsc.1, hsc.2, unipotentClosedSubgroup _ M'.specialFibre _ (kernelι ψ.specialFibreMap)
    hcl hU'⟩

/-- **KP Proposition 8.5.18 at constant depths over the maximal unramified integers.** -/
theorem unramifiedMoyPrasadKernel : UnramifiedMoyPrasadKernelStatement.{u} :=
  unramifiedMoyPrasadKernel_of_blocks multipliableRootBlockModel multipliableRootBlockKernel
    minimalCongruentKernelImage

end Langlands.Geometry.Building
