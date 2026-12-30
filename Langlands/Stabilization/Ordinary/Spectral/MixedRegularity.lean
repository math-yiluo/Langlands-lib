import Langlands.Stabilization.Ordinary.Spectral.InfiniteRegularity
import Langlands.Geometry.Manifold.LinearLieGroup.FiniteDimensionalUnitHomSmooth

/-! Local regularity for the mixed family of kernels. -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 5000

open AlgebraicGeometry CategoryTheory MeasureTheory Filter
open scoped CategoryTheory.MonObj CompactlySupported Classical Manifold ContDiff
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Automorphic.GroupSchemeFunctions Langlands.TraceFormula.Ordinary
open Langlands.RealReductive Langlands.LinearLieGroup Langlands.FiniteVectors Langlands.Archimedean

namespace Langlands.Stabilization.Ordinary.Spectral.KernelRank

section Pullback

variable {B X : Type} [Ring B] [Algebra ℝ B] [FiniteDimensional ℝ B] [TopologicalSpace B]
    [IsModuleTopology ℝ B] [Group X] [TopologicalSpace X] [IsTopologicalGroup X]
    (R : RealReductiveGroup B X)

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance 100] LieRing.ofAssociativeRing

/-- The homomorphism into the local group is only assumed continuous. -/
theorem rightSpace_pullback {M T : Type} [NormedAddCommGroup M] [NormedSpace ℝ M]
    [FiniteDimensional ℝ M] [Group T] [TopologicalSpace T] [IsTopologicalGroup T]
    [T2Space T] [LocallyCompactSpace T] [ChartedSpace M T] [LieGroup 𝓘(ℝ,M) ∞ T]
    (e : T →ₜ* X) (f : rightSpace R) (x : X) :
    ContMDiff 𝓘(ℝ, M) 𝓘(ℝ, ℂ) ∞ (fun t => f.val (e t * x)) := by
  let : MeasurableSpace T := borel T
  have : BorelSpace T := ⟨rfl⟩
  let := R.expChartedSpace
  let := R.lieGroup ∞
  let := R.rangeChartedSpace
  have hu := finiteDimensionalUnitHomSmooth M T B Measure.haar (R.toUnits.comp e.toMonoidHom)
    (R.isEmbedding.continuous.comp e.continuous)
  have hr : ContMDiff 𝓘(ℝ,M) 𝓘(ℝ,R.lieAlgebra) ∞ (R.rangeEquiv ∘ e) :=
    fun t => R.isExpLieAlgebra.contMDiffAt_of_val ((Units.contMDiff_val.comp hu) t)
  have he : ContMDiff 𝓘(ℝ,M) 𝓘(ℝ,R.lieAlgebra) ∞ e := by
    have h : R.rangeEquiv.symm ∘ (R.rangeEquiv ∘ e) = e :=
      funext fun t => R.rangeEquiv.symm_apply_apply (e t)
    rw [← h]
    exact (R.contMDiff_rangeEquiv_and_symm ∞).2.comp hr
  exact f.property.1.1.comp (he.mul contMDiff_const)

end Pullback

open CentralFibre CentralDatum.Level
open Langlands.Global.InfiniteAdelicGroupPoints

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] {A : CentralDatum F G} {L : A.Level}
    {E : NumberField.InfinitePlace F → Type} [∀ w, Ring (E w)]
    [∀ w, Algebra ℝ (E w)] [∀ w, FiniteDimensional ℝ (E w)] [∀ w, TopologicalSpace (E w)]
    [∀ w, IsModuleTopology ℝ (E w)]
    (R : ∀ w, RealReductiveGroup (E w) (PlaceGroupPoints F G (.inl w)))
    (U : ∀ v : FinitePlace F, {K : OpenSubgroup (PlaceGroupPoints F G (.inr v)) //
      IsCompact (K : Set (PlaceGroupPoints F G (.inr v)))})
    {d : ℕ} (hd : SmoothOfRelativeDimension d G.X.hom)

local notation "I∞" => InfiniteAdelicGroupPoints F G

/-- The homomorphism to the local group used by the mixed factors. -/
def archEvaluation (w : NumberField.InfinitePlace F) : I∞ →ₜ* PlaceGroupPoints F G (.inl w) :=
  (AdelicGroupPoints.atPlace F G (.inl w)).comp (ofInfinite F G)

include hd in
theorem mixed_arch (j : Factors.Index (mixed R U L)) (x : L.Domain) :
    (fun a : I∞ => archValue (mixed R U L) j (archInclusion L a * x.val)) ∈
      InfinitePlotSmoothFunctions F G := by
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G hd
  let := smoothIsManifold F G hd
  let := smoothLieGroup F G hd
  have : ContMDiffMul 𝓘(ℝ, ℂ) ∞ ℂ := by
    constructor
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact (contDiff_mul (𝕜 := ℝ) (𝔸 := ℂ)).contMDiff
  refine (isPlotSmooth_iff_contMDiff F G hd
    (fun a : I∞ => archValue (mixed R U L) j (archInclusion L a * x.val))).mpr ?_
  unfold archValue
  apply contMDiff_finsetProd
  rintro ⟨v,hv⟩ _
  cases v with
  | inl w =>
    simp only [Sum.isLeft_inl, ↓reduceIte]
    exact rightSpace_pullback (M := smoothModel F d) (R w) (archEvaluation w)
      (j ⟨Sum.inl w,hv⟩) (x.val ⟨Sum.inl w,hv⟩)
  | inr w =>
    simp only [Sum.isLeft_inr, Bool.false_eq_true, ↓reduceIte]
    exact contMDiff_const

include hd in
theorem mixed_regular (m : L.Measures) (hV : ∀ v, Sum.inl v ∈ L.V)
    (j : Factors.Index (mixed R U L)) (b : C_c(L.Domain, ℂ)) :
    LevelRegularity.Regular L hV (CentralLift.project m.dz L.character
      (outerProduct m (pure m (Factors.outer (mixed R U L) j)) b)) := by
  refine ⟨?_, infinite_regular (mixed R U L) j m hV hd (mixed_arch R U hd j) b⟩
  filter_upwards [mixed_finite R U m j] with k hk
  exact fun h x => hk h b x

include hd in
/-- Realize the family on the level with no extra lift or smoothness hypothesis
on the convolution. -/
theorem mixed_realization (m : L.Measures) (hV : ∀ v, Sum.inl v ∈ L.V)
    (hK : ∀ (k : A.D.K) v, AdelicGroupPoints.atPlace F G (Sum.inl v) (ofInfinite F G k.val) ∈
      (R v).maximalCompact)
    (hG : IsConnectedReductive G) [A.dz.IsHaarMeasure]
    (hD : IsClosed (domain A.Z : Set (AdelicGroupPoints F G)))
    (hinv : m.dg.IsInvInvariant)
    (hadm : ∀ π : L.Unitary.{0}, IsAdmissibleGKModule
      (linearRepresentation ((UnitaryOrbit.action π.val.model).comp
        (Factors.subgroup (mixed R U L)).subtype))) :
    Factors.Realization m (mixed R U L) :=
  Factors.of_regular (mixed R U L) hV hK m hd hG hD hinv hadm (mixed_regular R U hd m hV)

end Langlands.Stabilization.Ordinary.Spectral.KernelRank
