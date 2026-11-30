import Langlands.Geometry.Building.TorusFiltration.KernelImage
import Langlands.Geometry.Building.TorusFiltration.Lie
import Langlands.Geometry.Building.TorusFiltration.PositiveUnipotentProof
import Langlands.GroupScheme.Absolute.SolvableSemisimpleCentralizer.Geometry
import Langlands.GroupScheme.FppfQuotientTargetSmooth
import Langlands.GroupScheme.IntegralModel.CongruenceModelLieLatticeProof
import Langlands.GroupScheme.IntegralModel.HenselianReduction
import Langlands.GroupScheme.KernelMonomorphism
import Langlands.GroupScheme.Lie.SurjectiveDifferentialLifting
import Langlands.GroupScheme.Reductive.UnipotentQuotient

/-! # Special-fibre kernels of minimal congruent torus models -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Langlands.GroupScheme Langlands.GroupScheme.IntegralModel
open Langlands.BruhatTits.IntegralModels Langlands.LocalGalois.Separable
open scoped CategoryTheory.MonObj NNReal Pointwise

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 4096

namespace Langlands.Geometry.Building

/-- An intersection description of the deeper integral points and a corresponding
inclusion of Lie lattices give an fppf presentation of the full special-fibre kernel. -/
private theorem specialFibreKernel_of_intersection {R K : Type u} [CommRing R] [IsDomain R]
    [HenselianLocalRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    [IsAlgClosed (IsLocalRing.ResidueField R)]
    {G : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom G.X.hom]
    {M N P : IntegralModel R K G} (φ : N.Hom M (𝟙 G)) (ψ : P.Hom N (𝟙 G))
    (hM : M.IsSmooth) (hN : N.IsSmooth) (hP : P.IsSmooth)
    (hPoint : P.integralPoints = N.integralPoints ⊓ M.congruenceSubgroup)
    (hLie : N.lieLattice ⊓ (IsLocalRing.maximalIdeal R • M.lieLattice) ≤ P.lieLattice)
    (hConn : ConnectedSpace P.specialFibre.X.left) (hU : IsUnipotent P.specialFibre) :
    let f := φ.specialFibreMap
    let g := ψ.specialFibreMap
    Smooth (GroupScheme.kernel f).X.hom ∧ ConnectedSpace (GroupScheme.kernel f).X.left ∧
      IsUnipotent (GroupScheme.kernel f) ∧ IsClosedSubgroup (kernelι f) ∧
      ∃ q : P.specialFibre ⟶ GroupScheme.kernel f, q ≫ kernelι f = g ∧
        RelativeRoot.IsFppfQuotient (SubgroupFunctor.range (kernelι g)) q := by
  let κ := IsLocalRing.ResidueField R
  let f := φ.specialFibreMap
  let g := ψ.specialFibreMap
  let i := kernelι f
  let : Smooth N.specialFibre.X.hom := by
    have : Smooth N.group.X.hom := hN
    change Smooth (pullback.snd N.group.X.hom (residueBaseMap R))
    infer_instance
  let : Smooth P.specialFibre.X.hom := by
    have : Smooth P.group.X.hom := hP
    change Smooth (pullback.snd P.group.X.hom (residueBaseMap R))
    infer_instance
  have hi : IsClosedSubgroup i := kernelι_isClosedImmersion f
  let : IsAffineHom (GroupScheme.kernel f).X.hom := hi.isAffineHom
  let : LocallyOfFiniteType (GroupScheme.kernel f).X.hom := hi.locallyOfFiniteType
  let : IsReduced P.specialFibre.X.left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field κ _
      P.specialFibre.X.hom
  have hpoint {A B : IntegralModel R K G}
      (a : A.Hom B (𝟙 G)) (x : A.integralSections) :
      B.integralPointMap (rationalPoints.map a.hom x) = A.integralPointMap x := by
    simpa only [rationalPoints.map_apply, Grp.id_hom_hom, Category.comp_id] using
      a.integralPointMap_naturality x
  have hzero : g ≫ f = 0 := by
    apply Grp.hom_ext
    apply hom_ext_rationalPoints
    intro z
    obtain ⟨x, hx⟩ := P.reduction_surjective hP z
    rw [Grp.comp_hom_hom, ← Category.assoc]
    change _ = z ≫ (1 : P.specialFibre.X ⟶ M.specialFibre.X)
    rw [MonObj.comp_one]
    change rationalPoints.map f (rationalPoints.map g z) = 1
    rw [← hx, ← ψ.reduction_naturality, ← φ.reduction_naturality]
    have hxg : P.integralPointMap x ∈ P.integralPoints := ⟨x, rfl⟩
    have hxC : P.integralPointMap x ∈ M.congruenceSubgroup :=
      (Subgroup.mem_inf.mp (hPoint ▸ hxg)).2
    obtain ⟨y, hy, heq⟩ := (M.mem_congruenceSubgroup _).mp hxC
    have he : rationalPoints.map φ.hom (rationalPoints.map ψ.hom x) = y :=
      M.integralPointMap_injective
        ((hpoint φ _).trans ((hpoint ψ x).trans heq.symm))
    rwa [he]
  let q : P.specialFibre ⟶ GroupScheme.kernel f :=
    pullback.lift g (0 : P.specialFibre ⟶ Grp.trivial _) (by rw [hzero, zero_comp])
  have hqi : q ≫ i = g := pullback.lift_fst _ _ _
  have hqP : Function.Surjective (rationalPoints.map q) := by
    intro z
    obtain ⟨x, hx⟩ := N.reduction_surjective hN (rationalPoints.map i z)
    have hφx : M.reduction (rationalPoints.map φ.hom x) = 1 := by
      rw [φ.reduction_naturality, hx]
      exact (kernelPointsEquiv f _ z).property
    have hxC : N.integralPointMap x ∈ M.congruenceSubgroup :=
      ⟨rationalPoints.map φ.hom x, hφx, hpoint φ x⟩
    have hxt : N.integralPointMap x ∈ P.integralPoints := by
      rw [hPoint]
      exact Subgroup.mem_inf.mpr ⟨⟨x, rfl⟩, hxC⟩
    obtain ⟨y, hy⟩ := hxt
    have hψy : rationalPoints.map ψ.hom y = x :=
      N.integralPointMap_injective ((hpoint ψ y).trans hy)
    refine ⟨P.reduction y, ?_⟩
    apply (cancel_mono i.hom.hom).mp
    change (P.reduction y ≫ q.hom.hom) ≫ i.hom.hom = z ≫ i.hom.hom
    rw [Category.assoc, ← Grp.comp_hom_hom, hqi]
    change rationalPoints.map g (P.reduction y) = rationalPoints.map i z
    rw [← ψ.reduction_naturality, hψy, hx]
  have hqL : Function.Surjective (GenericLie.map R q) := by
    intro Z
    obtain ⟨X, hX⟩ := N.lieReduction_surjective hN (GenericLie.map R i Z)
    let V := Lie.targetMapLinear φ.hom (CommRingCat.of R) X
    have hV : M.lieReduction V = 0 := by
      change M.lieReduction (Lie.targetMapLinear φ.hom (CommRingCat.of R) X) = 0
      rw [φ.lieReduction_naturality, hX]
      apply (GenericLie.equiv R M.specialFibre).injective
      apply Additive.toMul.injective
      apply Subtype.ext
      let z := (GenericLie.equiv R (GroupScheme.kernel f) Z).toMul.val
      change (z ≫ i.hom.hom) ≫ f.hom.hom = 1
      exact (kernelPointsEquiv f _ z).property
    have hVm : V ∈ LinearMap.ker M.lieReduction := LinearMap.mem_ker.mpr hV
    have hVr : M.lieMap V ∈ (LinearMap.ker M.lieReduction).map M.lieMap := ⟨V, hVm, rfl⟩
    rw [M.ker_lieReduction hM, Submodule.map_smul'', ← LinearMap.range_eq_map] at hVr
    have he : M.lieMap V = N.lieMap X :=
      (φ.lieMap_naturality X).trans (GenericLie.map_id R _)
    have hXt : N.lieMap X ∈ P.lieLattice := hLie ⟨⟨X, rfl⟩, he ▸ hVr⟩
    obtain ⟨Y, hY⟩ := (P.mem_lieLattice _).mp hXt
    have hψY : Lie.targetMapLinear ψ.hom (CommRingCat.of R) Y = X :=
      N.lieMap_injective ((ψ.lieMap_naturality Y).trans ((GenericLie.map_id R _).trans hY))
    have hiL : Function.Injective (GenericLie.map R i) := by
      intro A B hab
      apply (GenericLie.equiv R (GroupScheme.kernel f)).injective
      apply Lie.targetMapLinear_injective i κ
      simpa only [GenericLie.map_apply, LinearEquiv.apply_symm_apply] using
        congrArg (GenericLie.equiv R N.specialFibre) hab
    refine ⟨P.lieReduction Y, hiL ?_⟩
    rw [← GenericLie.map_comp, hqi, ← ψ.lieReduction_naturality, hψY]
    exact hX
  have hqdiff : Function.Surjective (Lie.targetMapLinear q κ) := by
    intro Z
    obtain ⟨Y, hY⟩ := hqL ((GenericLie.equiv R (GroupScheme.kernel f)).symm Z)
    refine ⟨GenericLie.equiv R P.specialFibre Y, ?_⟩
    have h := congrArg (GenericLie.equiv R (GroupScheme.kernel f)) hY
    simpa only [GenericLie.map_apply, LinearEquiv.apply_symm_apply] using h
  let : Smooth q.hom.hom.left := Lie.smooth_of_surjective_differential q inferInstance hqdiff
  let : Surjective q.hom.hom.left :=
    SemisimpleCentralizer.surjective_of_rational_lifts q.hom.hom hqP
  have hq : RelativeRoot.IsFppfQuotient (SubgroupFunctor.range (kernelι g)) q :=
    ⟨inferInstance, inferInstance, inferInstance, by rw [← hqi, range_kernelι_comp_mono]⟩
  exact ⟨hq.smooth_target, q.hom.hom.left.surjective.connectedSpace q.hom.hom.left.continuous,
    hU.of_flat_surjective q, hi, q, hqi, hq⟩

/-- The Lie lattice shift of A.5.13(4) gives the image and smoothness of the full
special-fibre kernel in KP Proposition B.10.15. -/
private theorem minimalCongruentKernelImage_of_lattice_shift
    (hLattice : CongruenceModelLieLatticeStatement.{u}) :
    MinimalCongruentKernelImageStatement.{u} := by
  intro F _ _ _ _ T hT r s hrs
  let O := fixedFieldIntegers F
  let : HenselianLocalRing O := (fixedFieldIntegers_strictHenselian F).2.1
  let : IsDiscreteValuationRing O := (fixedFieldIntegers_strictHenselian F).1
  let : IsAlgClosed (IsLocalRing.ResidueField O) := (fixedFieldResidueIsAlgClosure F).isAlgClosed
  let : IsAffine T.X.left := SplittingAssembly.isAffine_of_isTorus T.toGrp hT
  let t := max s (r + 1)
  let M := (minimalCongruentModel F T hT r).val
  let N := (minimalCongruentModel F T hT s).val
  let P := (minimalCongruentModel F T hT t).val
  let φ := minimalCongruentModelHom F T hT hrs.le
  let ψ := minimalCongruentModelHom F T hT (le_max_left s (r + 1))
  have hM : M.IsSmooth := (minimalCongruentModel F T hT r).property.1
  have hN : N.IsSmooth := (minimalCongruentModel F T hT s).property.1
  have hP : P.IsSmooth := (minimalCongruentModel F T hT t).property.1
  have hPr : M.integralPoints = minimalCongruentPoints F T hT r :=
    (minimalCongruentModel F T hT r).property.2.2
  have hPs : N.integralPoints = minimalCongruentPoints F T hT s :=
    (minimalCongruentModel F T hT s).property.2.2
  have hPt : P.integralPoints = minimalCongruentPoints F T hT t :=
    (minimalCongruentModel F T hT t).property.2.2
  have hCr : M.congruenceSubgroup = minimalCongruentPoints F T hT (r + 1) :=
    minimalCongruentCongruence F T hT r M hM hPr
  have hPoint : P.integralPoints = N.integralPoints ⊓ M.congruenceSubgroup := by
    rw [hPt, hPs, hCr]
    rcases le_total s (r + 1) with h | h
    · rw [show t = r + 1 from max_eq_right h,
        inf_eq_right.mpr (minimalCongruentPoints_antitone F T hT h)]
    · rw [show t = s from max_eq_left h,
        inf_eq_left.mpr (minimalCongruentPoints_antitone F T hT h)]
  have hShift : IsLocalRing.maximalIdeal O • M.lieLattice =
      minimalCongruentLie F T hT (r + 1) := by
    have h := smul_lieLattice_eq_minimalCongruentLie F T hT hLattice r 1 hM hPr
    rwa [pow_one, Nat.cast_one] at h
  have hLie : N.lieLattice ⊓ (IsLocalRing.maximalIdeal O • M.lieLattice) ≤ P.lieLattice := by
    rw [hShift]
    change minimalCongruentLie F T hT s ⊓ minimalCongruentLie F T hT (r + 1) ≤
      minimalCongruentLie F T hT t
    rcases le_total s (r + 1) with h | h
    · rw [show t = r + 1 from max_eq_right h]
      exact inf_le_right
    · rw [show t = s from max_eq_left h]
      exact inf_le_left
  have hConn : ConnectedSpace P.specialFibre.X.left :=
    P.hasConnectedSpecialFibre_of_geometricallyConnected
      (P.hasGeometricallyConnectedSpecialFibre_of_geometricallyConnected
        (minimalCongruentModel F T hT t).property.2.1)
  have ht : 0 < t := (by positivity : (0 : ℝ≥0) < r + 1).trans_le (le_max_right s (r + 1))
  have hu := minimalCongruentPositiveUnipotent F T hT t P ht hP hPt
  exact specialFibreKernel_of_intersection φ ψ hM hN hP hPoint hLie hConn hu

/-- KP Proposition B.10.15 over the maximal unramified extension. -/
theorem minimalCongruentKernelImage : MinimalCongruentKernelImageStatement.{u} :=
  minimalCongruentKernelImage_of_lattice_shift IntegralModel.congruenceModelLieLattice

end Langlands.Geometry.Building
