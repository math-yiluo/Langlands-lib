import Langlands.BruhatTits.IntegralModels.MinimalCongruentFactorModels
import Langlands.BruhatTits.IntegralModels.TorusRootKernelCell
import Langlands.Geometry.Building.UnramifiedNormIwahoriZeroFixer
import Langlands.GroupScheme.IntegralModel.OrderedCellPullback
import Langlands.GroupScheme.IntegralModel.OrderedCellCongruence

/-! # The ordered open cell of a smooth model of `G(K)ᵐᶜ_{x,r}`

Let `𝒢_{x,0}` be the depth-zero model of a point `x` with a torus/root model family whose
ordered multiplication is an open immersion (module `MinimalCongruentDepthZeroCell`). For every
`r ≥ 0` and every smooth model `M` with integral points `G(K)ᵐᶜ_{x,r}`, the depth-`r` factor
models (module `MinimalCongruentFactorModels`) map to `M`, and their ordered multiplication is
an open immersion into `M`. The block models for multipliable roots are the supplied input
`MultipliableRootBlockModelStatement`.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal Pointwise
open Langlands.GroupScheme Langlands.Geometry.Building Langlands.LocalGalois.Separable

namespace Langlands.BruhatTits.IntegralModels

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {H : GroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))} [IsAffineHom H.X.hom]

section FactorSets

variable (B : MaximalUnramified.BuildingData F H) (hT : IsTorus B.centralizer.Z)
  (x : B.Apartment)

/-- The depth-`r` factor sets lie in `G(K)ᵐᶜ_{x,r}`. -/
theorem minimalCongruentFactorSet_subset (r : ℝ≥0) (o : Option (relativeRoots B.i)) :
    B.minimalCongruentFactorSet hT x r o ⊆
      (B.minimalCongruentMoyPrasad hT x r : Set (rationalPoints H)) := by
  cases o with
  | none => exact B.torusImageWith_le_moyPrasadWith _ x r
  | some a =>
    rintro _ ⟨u, hu, v, hv, rfl⟩
    refine (B.minimalCongruentMoyPrasad hT x r).mul_mem
      (B.filtration_le_moyPrasadWith _ x a r hu) ?_
    by_cases h2 : 2 • (a : characterLattice B.S) ∈ relativeRoots B.i
    · rw [B.apartment.doubleFiltration_of_mem x a _ h2] at hv
      exact B.filtration_le_moyPrasadWith _ x ⟨_, h2⟩ r hv
    · rw [B.apartment.doubleFiltration_of_not_mem x a _ h2] at hv
      rw [SetLike.mem_coe, Subgroup.mem_bot] at hv
      rw [hv]
      exact one_mem _

/-- The factor sets decrease with the depth. -/
theorem minimalCongruentFactorSet_antitone {r s : ℝ≥0} (h : r ≤ s)
    (o : Option (relativeRoots B.i)) :
    B.minimalCongruentFactorSet hT x s o ⊆ B.minimalCongruentFactorSet hT x r o := by
  cases o with
  | none =>
    exact Subgroup.map_mono (B.minimalCongruentTorusFiltration_antitone hT h)
  | some a =>
    rintro _ ⟨u, hu, v, hv, rfl⟩
    refine ⟨u, B.apartment.filtration_antitone x a (NNReal.coe_le_coe.mpr h) hu, v, ?_, rfl⟩
    by_cases h2 : 2 • (a : characterLattice B.S) ∈ relativeRoots B.i
    · rw [B.apartment.doubleFiltration_of_mem x a _ h2] at hv ⊢
      exact B.apartment.filtration_antitone x _ (NNReal.coe_le_coe.mpr h) hv
    · rw [B.apartment.doubleFiltration_of_not_mem x a _ h2] at hv ⊢
      exact hv

/-- The groups `G(K)ᵐᶜ_{x,r}` decrease with the depth. -/
theorem minimalCongruentMoyPrasad_antitone {r s : ℝ≥0} (h : r ≤ s) :
    B.minimalCongruentMoyPrasad hT x s ≤ B.minimalCongruentMoyPrasad hT x r :=
  B.moyPrasadWith_antitone (B.minimalCongruentTorusFiltration_antitone hT) x h

/-- At depth zero the root factor set is `U_{a,x,0}`: the doubled factor lies in it. -/
theorem minimalCongruentFactorSet_zero_some (a : relativeRoots B.i) :
    B.minimalCongruentFactorSet hT x 0 (some a) =
      (B.apartment.filtration x a 0 : Set (rationalPoints H)) := by
  change B.apartment.filtrationBlock x (fun _ => ((0 : ℝ≥0) : ℝ)) a = _
  have hle : B.apartment.doubleFiltration x a ((0 : ℝ≥0) : ℝ) ≤
      B.apartment.filtration x a ((0 : ℝ≥0) : ℝ) := by
    by_cases h2 : 2 • (a : characterLattice B.S) ∈ relativeRoots B.i
    · rw [B.apartment.doubleFiltration_of_mem x a _ h2]
      have h := B.apartment.filtration_double_le_half x a.2 h2 ((0 : ℝ≥0) : ℝ)
      simpa using h
    · rw [B.apartment.doubleFiltration_of_not_mem x a _ h2]
      exact bot_le
  apply Set.Subset.antisymm
  · rintro _ ⟨u, hu, v, hv, rfl⟩
    exact (B.apartment.filtration x a _).mul_mem hu (hle hv)
  · intro g hg
    exact ⟨g, hg, 1, (B.apartment.doubleFiltration x a _).one_mem, mul_one g⟩

end FactorSets

section Family

variable {B : MaximalUnramified.BuildingData F H} (hT : IsTorus B.centralizer.Z)
  {E : UnramifiedZeroDatum F H} (hrep : (torusCentralizer B.i).IsRepresentedBy E.i)
  {x : B.Apartment} {N₀ : IntegralModel (fixedFieldIntegers F) (inertiaFixedField F) H}
  (A : TorusRootModelFamilyData B E x {x} N₀)

include hrep in
/-- The generic factor maps of a torus/root model family are injective on rational points. -/
theorem TorusRootModelFamilyData.genericMap_injective (o : Option (relativeRoots B.i)) :
    Function.Injective (rationalPoints.map (A.genericMap o)) := by
  cases o with
  | none => exact fun y z h => hrep.1.right_cancellation y z h
  | some a => exact fun y z h => (A.rootModel a).isRootSubgroup.1.right_cancellation y z h

include hrep in
/-- The factors of a family over the single point `x` have the depth-zero factor sets as
integral points. -/
theorem TorusRootModelFamilyData.integralPoints_map_eq_factorSet_zero
    (o : Option (relativeRoots B.i)) :
    (((A.model o).integralPoints.map (rationalPoints.map (A.genericMap o)) :
        Subgroup (rationalPoints H)) : Set (rationalPoints H)) =
      B.minimalCongruentFactorSet hT x 0 o := by
  cases o with
  | none =>
    change ((A.torusModel.integralPoints.map (rationalPoints.map E.i) :
        Subgroup (rationalPoints H)) : Set (rationalPoints H)) =
      ((B.minimalCongruentTorusFiltration hT 0).map (rationalPoints.map B.centralizer.j) :
        Subgroup (rationalPoints H))
    rw [A.torusPoints_eq, B.minimalCongruentTorusFiltration_zero hT,
      ← E.centralizerTorusImage_zero_eq_torusIwahoriImage B hT hrep]
    rfl
  | some a =>
    change (((A.rootModel a).model.integralPoints.map
        (rationalPoints.map (A.rootModel a).inclusion) : Subgroup (rationalPoints H)) :
          Set (rationalPoints H)) = _
    rw [(A.rootModel a).integralPoints_eq, rootFixerDepth_singleton_self,
      minimalCongruentFactorSet_zero_some]

include hrep in
/-- **The depth-`r` factor models.** For each index of the family and every `r ≥ 0` there is
a smooth model of the factor group with geometrically connected fibres whose integral points
and congruence subgroups map onto the factor sets at depths `r` and `r + n`. -/
theorem TorusRootModelFamilyData.exists_minimalCongruentFactorModel
    (hmult : MultipliableRootBlockModelStatement.{u}) (o : Option (relativeRoots B.i))
    (r : ℝ≥0) :
    ∃ N : IntegralModel (fixedFieldIntegers F) (inertiaFixedField F) (A.genericGroup o),
      N.IsSmooth ∧ N.HasGeometricallyConnectedFibres ∧
      ((N.integralPoints.map (rationalPoints.map (A.genericMap o)) :
          Subgroup (rationalPoints H)) : Set (rationalPoints H)) =
        B.minimalCongruentFactorSet hT x r o ∧
      ∀ n : ℕ+, (((N.congruenceSubgroupAt n).map (rationalPoints.map (A.genericMap o)) :
          Subgroup (rationalPoints H)) : Set (rationalPoints H)) =
        B.minimalCongruentFactorSet hT x (r + ((n : ℕ) : ℝ≥0)) o := by
  cases o with
  | none =>
    obtain ⟨M, hM, hMc, hpts, hcong⟩ := exists_minimalCongruentTorusFactorModel B hT E hrep r
    exact ⟨M, hM, hMc, congrArg (fun S : Subgroup (rationalPoints H) =>
      (S : Set (rationalPoints H))) hpts, fun n => congrArg
        (fun S : Subgroup (rationalPoints H) => (S : Set (rationalPoints H))) (hcong n)⟩
  | some a =>
    have : IsAffineHom (A.rootModel a).rootGroup.X.hom :=
      (A.rootModel a).isAffineHom_rootGroup
    exact exists_rootBlockModel hmult B x a (A.rootModel a).inclusion
      (A.rootModel a).isRootSubgroup r

include hrep in
set_option maxHeartbeats 1600000 in
/-- **The ordered open cell for supplied factor models.** Let the family `A` over the point `x`
have an open ordered multiplication for the enumerations `aneg`, `apos` of the indivisible
roots positive on `-ν` and on `ν`, for a generic cocharacter `ν`. For every `r ≥ 0`, every
smooth model `M` of `H` with integral points `G(K)ᵐᶜ_{x,r}`, and smooth factor models `N j`
whose integral points map onto the factor sets at depth `r`, the ordered multiplication of any
model homomorphisms `φ j : N j → M` over the factor inclusions is an open immersion into
`M`. -/
theorem TorusRootModelFamilyData.isOpenImmersion_minimalCongruentCell
    (hN₀pts : N₀.integralPoints = B.minimalCongruentMoyPrasad hT x 0)
    (ν : cocharacterLattice B.S) (hν : IsGenericCocharacter B.i ν)
    {nneg npos : ℕ} (aneg : Fin nneg → relativeRoots B.i)
    (apos : Fin npos → relativeRoots B.i)
    (haneg : Set.range (fun j => (aneg j : characterLattice B.S)) =
      RelativeRoot.indivisiblePositiveRoots B.i (-ν))
    (hapos : Set.range (fun j => (apos j : characterLattice B.S)) =
      RelativeRoot.indivisiblePositiveRoots B.i ν)
    (hcell : IsOpenImmersion (A.orderedIntegralMultiplication aneg apos).left)
    (r : ℝ≥0) (M : IntegralModel (fixedFieldIntegers F) (inertiaFixedField F) H)
    (hM : M.IsSmooth) (hpts : M.integralPoints = B.minimalCongruentMoyPrasad hT x r)
    (N : ∀ j, IntegralModel (fixedFieldIntegers F) (inertiaFixedField F)
        (A.genericGroup (TorusRootModelFamilyData.orderedIntegralIndex aneg apos j)))
    (hNs : ∀ j, (N j).IsSmooth)
    (hNpts : ∀ j, (((N j).integralPoints.map (rationalPoints.map
        (A.genericMap (TorusRootModelFamilyData.orderedIntegralIndex aneg apos j))) :
        Subgroup (rationalPoints H)) : Set (rationalPoints H)) =
      B.minimalCongruentFactorSet hT x r
        (TorusRootModelFamilyData.orderedIntegralIndex aneg apos j))
    (φ : ∀ j, (N j).Hom M
        (A.genericMap (TorusRootModelFamilyData.orderedIntegralIndex aneg apos j))) :
    IsOpenImmersion (RelativeRoot.orderedMultiplication fun j => (φ j).hom).left := by
  classical
  obtain ⟨hdvr, hhens, hsep⟩ := fixedFieldIntegers_strictHenselian F
  let := hdvr
  let := hhens
  let := hsep
  let idx := TorusRootModelFamilyData.orderedIntegralIndex (C := B) aneg apos
  have hext := IntegralModel.fixedField_hasSmoothHomExtension IntegralModel.smoothHomExtension F
  have hid : ∀ {G : GroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))}
      (g : rationalPoints G), rationalPoints.map (𝟙 G) g = g := by
    intro G g
    simp only [rationalPoints.map_apply, Grp.id_hom_hom, Category.comp_id]
  have hmemN : ∀ j, ∀ g ∈ (N j).integralPoints,
      rationalPoints.map (A.genericMap (idx j)) g ∈ B.minimalCongruentFactorSet hT x r (idx j) := by
    intro j g hg
    rw [← hNpts j]
    exact ⟨g, hg, rfl⟩
  have hτ : ∀ j, Nonempty ((N j).Hom (A.model (idx j)) (𝟙 _)) := fun j =>
    hext _ _ (𝟙 _) (N j) (A.model (idx j)) (hNs j) fun g hg => by
      have h1 : rationalPoints.map (A.genericMap (idx j)) g ∈
          B.minimalCongruentFactorSet hT x 0 (idx j) :=
        minimalCongruentFactorSet_antitone B hT x (zero_le : (0 : ℝ≥0) ≤ r) (idx j) (hmemN j g hg)
      rw [← A.integralPoints_map_eq_factorSet_zero hT hrep (idx j)] at h1
      obtain ⟨g', hg', hgg'⟩ := h1
      rw [hid, ← A.genericMap_injective hrep (idx j) hgg']
      exact hg'
  let τ := fun j => (hτ j).some
  have hπ : Nonempty (M.Hom N₀ (𝟙 H)) := hext _ _ (𝟙 H) M N₀ hM fun g hg => by
    rw [hpts] at hg
    rw [hid, hN₀pts]
    exact minimalCongruentMoyPrasad_antitone B hT x (zero_le : (0 : ℝ≥0) ≤ r) hg
  let π := hπ.some
  by_cases hr : r = 0
  · subst hr
    refine IntegralModel.isOpenImmersion_orderedMultiplication_of_cellPullback π
      (fun j => A.genericMap (idx j)) N (fun j => A.model (idx j)) φ
      (fun j => A.modelMap (idx j)) τ hcell hM ?_
    refine IntegralModel.exists_cellLift_of_integralPoints_le π (fun j => A.genericMap (idx j))
      N (fun j => A.model (idx j)) (fun j => A.modelMap (idx j)) τ fun j g hg => ?_
    have h1 : rationalPoints.map (A.genericMap (idx j)) g ∈
        B.minimalCongruentFactorSet hT x 0 (idx j) := by
      rw [← A.integralPoints_map_eq_factorSet_zero hT hrep (idx j)]
      exact ⟨g, hg, rfl⟩
    rw [← hNpts j] at h1
    obtain ⟨g', hg', hgg'⟩ := h1
    rw [← A.genericMap_injective hrep (idx j) hgg']
    exact hg'
  · have hrpos : 0 < r := pos_of_ne_zero hr
    refine IntegralModel.isOpenImmersion_orderedMultiplication_of_factorization π
      (fun j => A.genericMap (idx j)) N (fun j => A.model (idx j)) φ
      (fun j => A.modelMap (idx j)) τ hcell hM fun g => ?_
    have hg : M.integralPointMap g ∈ B.minimalCongruentMoyPrasad hT x r := by
      rw [← hpts]
      exact ⟨g, rfl⟩
    obtain ⟨p, hp, hprod⟩ := B.minimalCongruentMoyPrasad_exists_orderedFactors hT x r hrpos ν hν
      aneg apos haneg hapos hg
    have hlift : ∀ j, ∃ z : (N j).integralSections,
        rationalPoints.map (A.genericMap (idx j)) ((N j).integralPointMap z) = p j := by
      intro j
      have h1 := hp j
      rw [← hNpts j] at h1
      obtain ⟨_, ⟨z, rfl⟩, hz⟩ := h1
      exact ⟨z, hz⟩
    choose z hz using hlift
    refine ⟨z, ?_⟩
    rw [← hprod]
    congr 1
    exact congrArg List.ofFn (funext fun j => (hz j).symm)

include hrep in
set_option maxHeartbeats 1600000 in
/-- **The ordered open cell of a smooth model of `G(K)ᵐᶜ_{x,r}`.** Let the family `A` over the
point `x` have an open ordered multiplication for the enumerations `aneg`, `apos` of the
indivisible roots positive on `-ν` and on `ν`, for a generic cocharacter `ν`. For every
`r ≥ 0` and every smooth model `M` of `H` with integral points `G(K)ᵐᶜ_{x,r}`, there are
depth-`r` factor models mapping to `M` whose ordered multiplication is an open immersion into
`M`. -/
theorem TorusRootModelFamilyData.exists_minimalCongruentCell
    (hmult : MultipliableRootBlockModelStatement.{u})
    (hN₀pts : N₀.integralPoints = B.minimalCongruentMoyPrasad hT x 0)
    (ν : cocharacterLattice B.S) (hν : IsGenericCocharacter B.i ν)
    {nneg npos : ℕ} (aneg : Fin nneg → relativeRoots B.i)
    (apos : Fin npos → relativeRoots B.i)
    (haneg : Set.range (fun j => (aneg j : characterLattice B.S)) =
      RelativeRoot.indivisiblePositiveRoots B.i (-ν))
    (hapos : Set.range (fun j => (apos j : characterLattice B.S)) =
      RelativeRoot.indivisiblePositiveRoots B.i ν)
    (hcell : IsOpenImmersion (A.orderedIntegralMultiplication aneg apos).left)
    (r : ℝ≥0) (M : IntegralModel (fixedFieldIntegers F) (inertiaFixedField F) H)
    (hM : M.IsSmooth) (hpts : M.integralPoints = B.minimalCongruentMoyPrasad hT x r) :
    ∃ (N : ∀ j, IntegralModel (fixedFieldIntegers F) (inertiaFixedField F)
        (A.genericGroup (TorusRootModelFamilyData.orderedIntegralIndex aneg apos j)))
      (φ : ∀ j, (N j).Hom M
        (A.genericMap (TorusRootModelFamilyData.orderedIntegralIndex aneg apos j))),
      (∀ j, (N j).IsSmooth ∧ (N j).HasGeometricallyConnectedFibres ∧
        (((N j).integralPoints.map (rationalPoints.map
            (A.genericMap (TorusRootModelFamilyData.orderedIntegralIndex aneg apos j))) :
            Subgroup (rationalPoints H)) : Set (rationalPoints H)) =
          B.minimalCongruentFactorSet hT x r
            (TorusRootModelFamilyData.orderedIntegralIndex aneg apos j) ∧
        ∀ n : ℕ+, ((((N j).congruenceSubgroupAt n).map (rationalPoints.map
            (A.genericMap (TorusRootModelFamilyData.orderedIntegralIndex aneg apos j))) :
            Subgroup (rationalPoints H)) : Set (rationalPoints H)) =
          B.minimalCongruentFactorSet hT x (r + ((n : ℕ) : ℝ≥0))
            (TorusRootModelFamilyData.orderedIntegralIndex aneg apos j)) ∧
      IsOpenImmersion (RelativeRoot.orderedMultiplication fun j => (φ j).hom).left := by
  have hext := IntegralModel.fixedField_hasSmoothHomExtension IntegralModel.smoothHomExtension F
  let idx := TorusRootModelFamilyData.orderedIntegralIndex (C := B) aneg apos
  choose N hNs hNc hNpts hNcong using
    fun j => A.exists_minimalCongruentFactorModel hT hrep hmult (idx j) r
  have hφ : ∀ j, Nonempty ((N j).Hom M (A.genericMap (idx j))) := fun j =>
    hext _ _ (A.genericMap (idx j)) (N j) M (hNs j) fun g hg => by
      rw [hpts]
      apply minimalCongruentFactorSet_subset B hT x r (idx j)
      rw [← hNpts j]
      exact ⟨g, hg, rfl⟩
  exact ⟨N, fun j => (hφ j).some, fun j => ⟨hNs j, hNc j, hNpts j, hNcong j⟩,
    A.isOpenImmersion_minimalCongruentCell hT hrep hN₀pts ν hν aneg apos haneg hapos hcell r M
      hM hpts N hNs hNpts _⟩

end Family

end Langlands.BruhatTits.IntegralModels
