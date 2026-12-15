import Batteries.Tactic.OpenPrivate
import Langlands.Analysis.Local.ProductQuotientMeasures
import Langlands.Shimura.PEL.HarrisKottwitzRegularSliceCovolume
import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzFiniteCovolumeTransport

/-! # The rational diagonal in the product of the orbital centralizers -/

noncomputable section
open MeasureTheory NumberField Topology TopologicalSpace Set
open Langlands.BaseChange Langlands.Global Langlands.QuotientIntegration
open Langlands.Shimura.AlgebraInvolution Langlands.Shimura.KottwitzLocal
open Langlands.Shimura.KottwitzGlobal Langlands.Shimura.KottwitzUnramified
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1000000

open private discreteTopology_finiteDiagonal_of_compatible from
  Langlands.Shimura.PEL.HarrisKottwitzRegularSliceCovolume

namespace Langlands.Shimura.PEL.KottwitzPointCount

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace finiteAdelicMeasurableSpace
  finiteAdelicBorelSpace localPointsMeasurableSpace localPointsBorelSpace
  primeToPointsMeasurableSpace primeToPointsBorelSpace

variable {B : Type} [Ring B] [Algebra ℚ B] [Module.Finite ℚ B]
  {τ : AlgebraInvolution ℚ B} {p : ℕ} [Fact p.Prime]
  {G P : Type*} [Group G] [Group P] [TopologicalSpace G] [TopologicalSpace P]
  {A : Subgroup G} {C : Subgroup P}
  (eA : τ.PrimeToPoints p ≃ₜ* A) (eC : τ.Points (BaseField p) ≃ₜ* C)

/-- Split the finite centralizer and order the two factors as in the orbital test. -/
def finiteOrbitEquiv : τ.FiniteAdelicPoints ≃ₜ* A.prod C :=
  ((localSplit p τ).trans (ContinuousMulEquiv.mk'
    ((Homeomorph.prodComm _ _).trans (eA.toHomeomorph.prodCongr eC.toHomeomorph))
    fun x y => Prod.ext (map_mul eA x.2 y.2) (map_mul eC x.1 y.1))).trans
      (prodSubgroupHomeomorph A C).symm

/-- The rational points acting by left translation on the two conjugators. -/
def finiteOrbitDiagonal : Subgroup (G × P) :=
  (τ.finiteAdelicDiagonal.range.map (finiteOrbitEquiv eA eC).toMonoidHom).map (A.prod C).subtype

theorem finiteOrbitDiagonal_le : finiteOrbitDiagonal eA eC ≤ A.prod C := by
  rintro _ ⟨x, _, rfl⟩
  exact x.property

theorem finiteOrbitDiagonal_subgroupOf :
    τ.finiteAdelicDiagonal.range.map (finiteOrbitEquiv eA eC).toMonoidHom =
      (finiteOrbitDiagonal eA eC).subgroupOf (A.prod C) := by
  ext x
  exact ⟨fun hx => ⟨x, hx, rfl⟩, fun ⟨y, hy, he⟩ => (Subtype.ext he : y = x) ▸ hy⟩

variable (F : FiniteCentralizerHaar τ p) (Q : FiniteCentralizerQuotient τ F.product)

include Q in
theorem finiteOrbitDiagonal_discrete : DiscreteTopology (finiteOrbitDiagonal eA eC) := by
  let : F.product.IsHaarMeasure := F.haar
  have hd := discreteTopology_finiteDiagonal_of_compatible τ F.product Q
  have h := SetLike.isDiscrete_iff_discreteTopology.mpr hd
  exact SetLike.isDiscrete_iff_discreteTopology.mp
    ((h.image (finiteOrbitEquiv eA eC).toHomeomorph.isEmbedding.isInducing).image
      IsEmbedding.subtypeVal.isInducing)

variable [IsTopologicalGroup G] [IsTopologicalGroup P]
  [SecondCountableTopology G] [SecondCountableTopology P]
  [MeasurableSpace G] [MeasurableSpace P] [BorelSpace G] [BorelSpace P]
  (μA : Measure A) (μC : Measure C) [SigmaFinite μA] [SigmaFinite μC]

local instance subgroupBorel {X : Type*} [Group X] [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X] (S : Subgroup X) : BorelSpace S :=
  Subtype.borelSpace (· ∈ S)

omit [IsTopologicalGroup G] [IsTopologicalGroup P] in
theorem finiteOrbitEquiv_map (ha : F.away = μA.map eA.symm) (hc : F.atP = μC.map eC.symm) :
    F.product.map (finiteOrbitEquiv eA eC) = productSubgroupMeasure A C μA μC := by
  let s := localSplit p τ
  let : SecondCountableTopology (FiniteAdeles ℚ) := finiteAdeles_secondCountableTopology ℚ
  let : SecondCountableTopology τ.FiniteAdelicPoints := points_secondCountableTopology τ _
  let : SecondCountableTopology (τ.Points (BaseField p)) :=
    (s.symm.toHomeomorph.isEmbedding.comp
      (isEmbedding_prodMkLeft (1 : τ.PrimeToPoints p))).secondCountableTopology
  have hA : Measurable (eA.symm : A → τ.PrimeToPoints p) := eA.symm.continuous.measurable
  have hC : Measurable (eC.symm : C → τ.Points (BaseField p)) := eC.symm.continuous.measurable
  have hs : Measurable (s.symm : _ → τ.FiniteAdelicPoints) := s.symm.continuous.measurable
  have he : Measurable (finiteOrbitEquiv eA eC : _ → A.prod C) := (finiteOrbitEquiv eA eC).continuous.measurable
  let : SecondCountableTopology A := TopologicalSpace.Subtype.secondCountableTopology (A : Set G)
  have hp : Measurable ((prodSubgroupHomeomorph A C).symm : _ → A.prod C) := (prodSubgroupHomeomorph A C).symm.continuous.measurable
  change ((F.atP.prod F.away).map s.symm).map _ = (μA.prod μC).map (prodSubgroupHomeomorph A C).symm
  rw [ha, hc, Measure.map_prod_map _ _ hC hA, Measure.map_map he hs,
    Measure.map_map (he.comp hs) (hC.prodMap hA), ← Measure.prod_swap (μ := μC) (ν := μA),
    Measure.map_map hp measurable_swap]
  congr 1
  funext x
  change finiteOrbitEquiv eA eC (s.symm (eC.symm x.1, eA.symm x.2)) = _
  apply (prodSubgroupHomeomorph A C).injective
  change (eA (s (s.symm (eC.symm x.1, eA.symm x.2))).2,
    eC (s (s.symm (eC.symm x.1, eA.symm x.2))).1) =
      prodSubgroupHomeomorph A C ((prodSubgroupHomeomorph A C).symm x.swap)
  rw [s.apply_symm_apply, eA.apply_symm_apply, eC.apply_symm_apply,
    ContinuousMulEquiv.apply_symm_apply]
  rfl

/-- The counting quotient of the product centralizer with the prescribed total mass. -/
theorem finiteOrbitDiagonal_quotient (ha : F.away = μA.map eA.symm) (hc : F.atP = μC.map eC.symm) :
    ∃ ν : Measure (LeftQuotient ((finiteOrbitDiagonal eA eC).subgroupOf (A.prod C))),
      IsCompatible ((finiteOrbitDiagonal eA eC).subgroupOf (A.prod C))
        (productSubgroupMeasure A C μA μC) Measure.count ν ∧ ν univ = Q.measure univ := by
  have h := isCompatible_map_count (finiteOrbitEquiv eA eC) (finiteOrbitDiagonal_subgroupOf eA eC)
    F.product Q.measure Q.compatible
  rw [finiteOrbitEquiv_map eA eC F μA μC ha hc] at h
  refine ⟨_, h, ?_⟩
  rw [Measure.map_apply (Homeomorph.measurable _) MeasurableSet.univ, preimage_univ]

end Langlands.Shimura.PEL.KottwitzPointCount
