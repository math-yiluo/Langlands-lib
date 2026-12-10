import Langlands.Covering.CentralCoverConvolutionPowers
import Langlands.Covering.CentralCoverLocalFinitenessCenterStability
import Langlands.Covering.CentralCoverLocalFinitenessProof
import Langlands.Covering.CentralCoverUniformGrowthCompare
import Langlands.Covering.CentralCoverSmoothLevelAction

/-! # Automorphy of solutions of the covering local finiteness equations -/

noncomputable section

universe u v

open AlgebraicGeometry CategoryTheory Set
open scoped Classical CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover

open Langlands.GroupScheme Langlands.Global AdelicGroupPoints InfiniteAdelicGroupPoints
open Langlands.Automorphic.GroupSchemeFunctions RepresentationGrowth

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {π : E →* AdelicGroupPoints F G} (hπ : IsFiniteCentralCovering π)
  {d : ℕ} (hsmooth : SmoothOfRelativeDimension d G.X.hom)
  (hcalc : AdelicDifferentialCommutator F G hsmooth)

local notation "Z" => AdelicEnvelopingCenter F G hsmooth

private theorem isInfiniteSubgroupFinite_of_coverConvolutionEquation
    (Kinf : Subgroup (InfiniteAdelicGroupPoints F G)) {m : ℕ} (h : Fin m → E → ℂ)
    {φ : E → ℂ} (hφ : Continuous φ) (b : Fin m → ℂ) {c : ℂ} (hc : c ≠ 0)
    (hh : ∀ i, IsCoverTestFunction π (h i) ∧ IsInfiniteSubgroupFinite π Kinf (fun x => h i x⁻¹))
    (heq : ∀ x, ∑ i, b i * coverRightConvolution hπ (h i) φ x = c * φ x) :
    IsInfiniteSubgroupFinite π Kinf φ := by
  let K := infiniteSubgroupPreimage π Kinf
  let C (i : Fin m) := coverRightConvolution hπ (h i) φ
  let B (i : Fin m) := Submodule.span ℂ (range fun k : K => fun x : E => C i (x * k))
  let Bsum : Submodule ℂ (E → ℂ) := ⨆ i, B i
  let (i : Fin m) : FiniteDimensional ℂ (B i) :=
    isInfiniteSubgroupFinite_coverRightConvolution hπ Kinf (hh i).1.1.1 (hh i).1.2.1 hφ (hh i).2
  let : FiniteDimensional ℂ Bsum := Submodule.finiteDimensional_iSup B
  refine Submodule.finiteDimensional_of_le
    (Submodule.span_le.2 ?_ : Submodule.span ℂ (range fun k : K => fun x : E => φ (x * k)) ≤ Bsum)
  rintro _ ⟨k, rfl⟩
  change (fun x : E => φ (x * k)) ∈ Bsum
  have hfun : (fun x : E => φ (x * k)) =
      c⁻¹ • ∑ i, b i • (fun x : E => C i (x * k)) := by
    funext x
    simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, C]
    rw [heq, inv_mul_cancel_left₀ hc]
  rw [hfun]
  refine Bsum.smul_mem _ (Bsum.sum_mem fun i _ => Bsum.smul_mem _ ?_)
  exact (le_iSup B i) (Submodule.subset_span ⟨k, rfl⟩)

private def coverCenterOrbitMap {φ : E → ℂ} (hφ : IsSmoothFunction π φ) : Z →ₗ[ℂ] (E → ℂ) where
  toFun z := coverEnvelopingValue hcalc hφ z.val
  map_add' y z := by
    funext x
    simp only [coverEnvelopingValue, Subalgebra.coe_add, map_add, LinearMap.add_apply]
    rfl
  map_smul' c z := by
    funext x
    simp only [coverEnvelopingValue, Subalgebra.coe_smul, map_smul, LinearMap.smul_apply]
    rfl

include hπ in
omit [LocallyOfFiniteType G.X.hom] in
private theorem isCenterFinite_of_coverCenterOrbitMap_le {φ : E → ℂ}
    (hφ : IsSmoothFunction π φ) (B : Submodule ℂ (E → ℂ)) [FiniteDimensional ℂ B]
    (hB : LinearMap.range (coverCenterOrbitMap hsmooth hcalc hφ) ≤ B) :
    IsCenterFinite hsmooth hcalc π φ := by
  obtain ⟨L, hL, hfix⟩ := hφ.2.2
  let f : coverSmoothLevel π L := ⟨φ, hφ.1, hφ.2.1, hfix⟩
  let action := coverSmoothLevelEnvelopingAction hπ hsmooth hcalc hL
  let orbit := coverCenterOrbitMap hsmooth hcalc hφ
  let J : Ideal Z :=
    { carrier := LinearMap.ker orbit
      zero_mem' := (LinearMap.ker orbit).zero_mem
      add_mem' := fun hy hz => (LinearMap.ker orbit).add_mem hy hz
      smul_mem' := fun y z hz => by
        have hz' : action z.val f = 0 := Subtype.ext (show orbit z = 0 from hz)
        change (action (y.val * z.val) f).val = (0 : E → ℂ)
        rw [map_mul, Module.End.mul_apply, hz', map_zero]
        rfl }
  have hJ : J.restrictScalars ℂ = LinearMap.ker orbit := rfl
  let : FiniteDimensional ℂ (LinearMap.range orbit) := Submodule.finiteDimensional_of_le hB
  refine ⟨J, ?_, fun z hz x t ht => ?_⟩
  · rw [hJ]
    exact Module.Finite.of_surjective orbit.quotKerEquivRange.symm.toLinearMap
      orbit.quotKerEquivRange.symm.surjective
  · have hz' : coverEnvelopingValue hcalc hφ z.val = 0 := hz
    change (plotSmoothEnvelopingAction F G hsmooth hcalc z.val t).val 1 = 0
    rw [← coverEnvelopingValue_of_slice hcalc hπ hφ z.val ht, hz']
    rfl

section Solutions

variable [IsAffineHom G.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {iT : T.toGrp ⟶ G} {ν : cocharacterLattice T}
  {Ua : simpleRelativeRoots iT ν → GroupScheme (Spec (CommRingCat.of F))}
  [∀ α, IsAffine (Ua α).X.left] {uMap : ∀ α, Ua α ⟶ G}
  [∀ α, IsClosedImmersion (uMap α).hom.hom.left]
  {t : simpleRelativeRoots iT ν → AdelicGroupPoints F T.toGrp} {r n : ℕ}
  {z : Fin r → AdelicGroupPoints F T.toGrp} {W : TopologicalSpace.Opens (Fin n → ℂ)}
  {σ : rationalSubgroup F G →* E}
  (D : LocalFinitenessCoverData π σ iT ν uMap t z)
  (X : CoverLocalFinitenessData E (simpleRelativeRoots iT ν) r n W)
  {N : ℕ} (rho : MatrixRepresentation G (Fin N)) (hN : 0 < N) (hrho : IsClosedSubgroup rho)
  (R : ℝ) (L : Subgroup E)

local notation "Growth[" Q "]" => UniformGrowthFrechetSpace hsmooth hcalc rho π σ hN hrho Q L
local notation "value[" Q "]" => UniformGrowthFrechetSpace.toFun hsmooth hcalc rho π σ hN hrho Q L
local notation "sol[" Q "]" => X.solutions hπ D rho hN hrho hsmooth hcalc Q L

/-- Every solution of the covering local finiteness system is automorphic when
the inverted convolution kernels have finite archimedean compact type. -/
def CoverLocalFinitenessSolutionAutomorphyStatement : Prop :=
  IsConnectedReductive G → IsMaximalSplitTorus iT → IsGenericCocharacter iT ν →
    IsRationalLift π σ → X.IsAdmissible π →
    ∀ Kinf : Subgroup (InfiniteAdelicGroupPoints F G),
      (∀ i k, IsInfiniteSubgroupFinite π Kinf (fun x => X.h i k x⁻¹)) →
      IsFiniteLevelSubgroup π L → IsCompact (L : Set E) →
      ∀ (s : W) (f : Growth[R]), f ∈ sol[R] s →
        IsCoverAutomorphicFunctionOn hsmooth hcalc π σ.range Kinf rho (value[R] f)

set_option maxHeartbeats 800000 in
theorem coverLocalFinitenessSolutionAutomorphy :
    CoverLocalFinitenessSolutionAutomorphyStatement hπ hsmooth hcalc D X rho hN hrho R L := by
  intro hG hT hν hσ hX Kinf hK hL hLc s f hf
  let φ := value[R] f
  let hφ := UniformGrowthFrechetSpace.isSmoothFunction hsmooth hcalc rho π σ hN hrho R L hL f
  obtain ⟨U, _, hsU, R₀, hR₀⟩ := coverLocalFiniteness F G T iT ν hG hT hν E π σ hπ hσ
    Ua uMap t r z D rho hN hrho hsmooth hcalc n W X hX L hL hLc s
  let Q := max R R₀
  obtain ⟨m, ℓ, _, _, hspan⟩ := hR₀ Q (le_max_right _ _)
  let eval : Growth[Q] →ₗ[ℂ] (E → ℂ) :=
    { toFun := value[Q]
      map_add' := UniformGrowthFrechetSpace.toFun_add hsmooth hcalc rho π σ hN hrho Q L
      map_smul' := UniformGrowthFrechetSpace.toFun_smul hsmooth hcalc rho π σ hN hrho Q L }
  let B := LinearMap.range (eval.comp (ℓ s).toLinearMap)
  have hB (g : Growth[R]) (hg : g ∈ sol[R] s) : value[R] g ∈ B := by
    let g' := UniformGrowthFrechetSpace.weakenCLM hsmooth hcalc rho π σ hN hrho
      hπ.isCoveringMap (show R ≤ Q from le_max_left _ _) le_rfl g
    have hg' : g' ∈ sol[Q] s := by
      simpa only [g', CoverLocalFinitenessData.solutions, mem_ofPred_eq,
        UniformGrowthFrechetSpace.toFun_weakenCLM] using hg
    obtain ⟨a, ha⟩ := hspan s hsU hg'
    exact ⟨a, congrArg value[Q] ha⟩
  refine ⟨(f : uniformGrowthLevelSubmodule hsmooth hcalc rho π σ R L).property.1,
    hφ, ?_, ?_, ?_⟩
  · obtain ⟨i, hi⟩ := hX.2.2.2.1 s
    exact isInfiniteSubgroupFinite_of_coverConvolutionEquation hπ Kinf (X.h i) hφ.1
      (fun k => X.b i k s) hi (fun k => ⟨hX.1 i k, hK i k⟩) (hf.1 i)
  · apply isCenterFinite_of_coverCenterOrbitMap_le hπ hsmooth hcalc hφ B
    rintro _ ⟨a, rfl⟩
    exact hB _ (coverLocalFinitenessCenterStability hπ hsmooth hcalc D X rho hN hrho R L
      hG hT hν hX hL s f hf a)
  · obtain ⟨slices, hSlice, hbound⟩ :=
      (f : uniformGrowthLevelSubmodule hsmooth hcalc rho π σ R L).property.2.2.2
    obtain ⟨C, hC⟩ := hbound 1
    refine ⟨max C 1, lt_of_lt_of_le one_pos (le_max_right _ _), R, fun x => ?_⟩
    have hx := hC x
    rw [map_one, Module.End.one_apply, (hSlice x).apply_one] at hx
    exact hx.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.rpow_nonneg (adelicSourceNorm_pos F G rho hN (π x)).le _))

end Solutions

end Langlands.Covering.CentralCover
