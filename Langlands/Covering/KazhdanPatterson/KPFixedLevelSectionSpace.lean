import Langlands.Covering.CentralCoverUniformGrowthCountable
import Langlands.Covering.KazhdanPatterson.KPCoverFiniteCentralCovering
import Langlands.Covering.KazhdanPatterson.KPCoverUniformGrowthForms
import Langlands.Global.ArchimedeanEnvelopingFiltration
import Mathlib.LinearAlgebra.Dimension.Free

/-! # A completely metrizable space of fixed-level Kazhdan–Patterson sections -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Filter Set TopologicalSpace Topology
open scoped CategoryTheory.MonObj

namespace Langlands.KazhdanPatterson

open Langlands.Global Langlands.GeneralLinear Langlands.Covering Langlands.Covering.CentralCover
open Langlands.Covering.GenuineAutomorphic
open Langlands.Automorphic.GroupSchemeFunctions (AdelicDifferentialCommutator AdelicEnvelopingAlgebra)
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

universe u w

variable {K : Type u} [Field K] [NumberField K] {r : ℕ}

section Operators

variable {d : ℕ} (hsmooth : SmoothOfRelativeDimension d (kpLinearScheme K r).X.hom)
  (hcalc : AdelicDifferentialCommutator K (kpLinearScheme K r) hsmooth)

include hcalc in
/-- Bases of the finite degree pieces give a countable spanning family in the
archimedean enveloping algebra of the adelic group scheme `GL_r`. -/
theorem exists_countable_enveloping_spanningFamily :
    ∃ (I : Type) (_ : Countable I)
      (a : I → AdelicEnvelopingAlgebra K (kpLinearScheme K r) hsmooth),
      Submodule.span ℂ (range a) = ⊤ := by
  let e := GeneralLinearGroupPoints.infiniteEnvelopingEquiv K r hsmooth hcalc
  let P := ArchimedeanGL.envelopingDegreeFiltration K r
  let b (m : ℕ) := Module.finBasis ℂ (P m)
  let I := Σ m : ℕ, Fin (Module.finrank ℂ (P m))
  let a : I → AdelicEnvelopingAlgebra K (kpLinearScheme K r) hsmooth :=
    fun i => e.symm (b i.1 i.2)
  refine ⟨I, inferInstance, a, top_unique ?_⟩
  intro x _
  obtain ⟨m, hm⟩ := ArchimedeanGL.exists_mem_envelopingDegreeFiltration K r (e x)
  let T := e.symm.toLinearEquiv.toLinearMap.comp (P m).subtype
  have hspan : Submodule.span ℂ (range (b m)) ≤ (Submodule.span ℂ (range a)).comap T := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    exact Submodule.subset_span ⟨⟨m, i⟩, rfl⟩
  have hx := hspan ((b m).mem_span ⟨e x, hm⟩)
  change e.symm (e x) ∈ Submodule.span ℂ (range a) at hx
  simpa only [AlgEquiv.symm_apply_apply] using hx

end Operators

variable {n : ℕ} [NeZero n] {A : Type w} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A) (c : ℤ)
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
  (hA : ∀ a : A, a ^ n = 1) (σ : RationalGL K r →* D.cocycle.Extension)
  (hσ : ∀ g, kpNumberFieldAdelicProjection D (σ g) = AdelicGL.rational K r g)
  (ω : kpPowerCenterPreimage D c →* ℂˣ)

local notation "E" => D.cocycle.Extension
local instance : TopologicalSpace E := D.adelicTopology

variable {d N : ℕ} (hsmooth : SmoothOfRelativeDimension d (kpLinearScheme K r).X.hom)
  (hcalc : AdelicDifferentialCommutator K (kpLinearScheme K r) hsmooth)
  (rho : GroupScheme.MatrixRepresentation (kpLinearScheme K r) (Fin N))
  (hN : 0 < N) (hrho : GroupScheme.IsClosedSubgroup rho)
  (R : ℝ) (level : Subgroup D.cocycle.Extension)

local notation "p" => kpNumberFieldAdelicProjection D
local notation "π₀" => linearSchemeProjection p
local notation "𝔉" => UniformGrowthFrechetSpace hsmooth hcalc rho π₀ 1 hN hrho R level
local notation "toF" => UniformGrowthFrechetSpace.toFun hsmooth hcalc rho π₀ 1 hN hrho R level
local notation "ev" => UniformGrowthFrechetSpace.evalCLM hsmooth hcalc rho π₀ 1 hN hrho R level
local notation "𝒰" => kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ
local notation "𝒮" => kpEisensteinSections D c σ hOpen hπ hA hσ ω

include D c hOpen hπ hA σ hσ ω hsmooth hcalc rho hN hrho R level

/-- The fixed-level model is the submodule of the uniform-growth space satisfying
the Kazhdan–Patterson section laws. The ambient left invariance is trivial. -/
def kpFixedLevelSectionSpace : Submodule ℂ 𝔉 :=
  Submodule.comap ({
    toFun := toF
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl } : 𝔉 →ₗ[ℂ] E → ℂ) 𝒮

local notation "𝒱" => kpFixedLevelSectionSpace D c hOpen hπ hA σ hσ ω hsmooth hcalc rho hN hrho R level

/-- The model's underlying section, evaluated as a function on the adelic cover. -/
def kpFixedLevelSectionSpace.toLinearMap : 𝒱 →ₗ[ℂ] E → ℂ where
  toFun v := toF v.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

local notation "j" => kpFixedLevelSectionSpace.toLinearMap D c hOpen hπ hA σ hσ ω hsmooth hcalc
  rho hN hrho R level

theorem kpFixedLevelSectionSpace.toLinearMap_mem (v : 𝒱) : j v ∈ 𝒮 := v.property

theorem kpFixedLevelSectionSpace.continuous_eval (e : E) :
    Continuous (fun v : 𝒱 => j v e) :=
  (ev e).continuous.comp continuous_subtype_val

/-- At finite level the inducing laws give a closed set, since all their equalities
are expressed using continuous point evaluations. -/
theorem kpFixedLevelSectionSpace.isClosed (hL : IsFiniteLevelSubgroup π₀ level) :
    IsClosed (𝒱 : Set 𝔉) := by
  let M := kpPowerCenterPreimage D c
  let hM := kpPowerCenterPreimage_le_borelPreimage D c
  let t (m : M) := (ω m : ℂ) * (borelHalfModulus p ⟨m, hM m.property⟩ : ℂ)
  have hset : (𝒱 : Set 𝔉) =
      {f | (∀ m : M, ∀ e : E, toF f (m * e) = t m * toF f e) ∧
        (∀ (a b : ℕ) (h : a + b = r) (x : AdelicBlockUnipotent K a b) (e : E),
          toF f ((𝒰).lift h x * e) = toF f e) ∧
        ∀ (z : Fin r → Kˣ) (e : E),
          toF f (σ (GroupScheme.GeneralLinear.diagonalMatrixUnits K z) * e) = toF f e} := by
    ext f
    change (toF f ∈ 𝒮) ↔ _
    rw [kpEisensteinSections, Submodule.mem_inf, mem_borelInducedFunctions,
      mem_rationalTorusInvariantFunctions]
    constructor
    · rintro ⟨⟨_, _, _, hm, hu⟩, hr⟩
      exact ⟨hm, fun _ _ h x e => hu h x e, hr⟩
    · rintro ⟨hm, hu, hr⟩
      exact ⟨⟨continuous_toFun p hsmooth hcalc rho 1 hN hrho R level f,
        isArchimedeanSmooth_toFun p hsmooth hcalc rho 1 hN hrho R level f,
        hasFiniteLevel_toFun p hsmooth hcalc rho 1 hN hrho R level hL f,
        hm, fun {a b} => hu a b⟩, hr⟩
  rw [hset]
  simp only [Set.ofPred_and, Set.ofPred_forall]
  refine (isClosed_iInter fun m => isClosed_iInter fun e => ?_).inter
    ((isClosed_iInter fun a => isClosed_iInter fun b => isClosed_iInter fun h =>
      isClosed_iInter fun x => isClosed_iInter fun e => ?_).inter
    (isClosed_iInter fun z => isClosed_iInter fun e => ?_))
  · exact isClosed_eq (ev (m * e)).continuous (continuous_const.mul (ev e).continuous)
  · exact isClosed_eq (ev ((𝒰).lift h x * e)).continuous (ev e).continuous
  · exact isClosed_eq (ev (σ (GroupScheme.GeneralLinear.diagonalMatrixUnits K z) * e)).continuous
      (ev e).continuous

/-- The fixed-level section model has a completely metrizable derivative topology. -/
theorem kpFixedLevelSectionSpace.isCompletelyMetrizableSpace [Finite A]
    (hL : IsFiniteLevelSubgroup π₀ level) : IsCompletelyMetrizableSpace 𝒱 := by
  let : IsTopologicalGroup E := D.adelic_isTopologicalGroup hOpen
  obtain ⟨I, hI, a, ha⟩ := exists_countable_enveloping_spanningFamily hsmooth hcalc
  let : Countable I := hI
  have hp : IsFiniteCentralCovering π₀ := isFiniteCentralCovering_kpCoverProjection D hOpen hπ
  let : IsCompletelyMetrizableSpace 𝔉 :=
    UniformGrowthFrechetSpace.isCompletelyMetrizableSpace_of_countable_span
      hsmooth hcalc rho π₀ 1 hN hrho R level hp hL a ha
  exact (kpFixedLevelSectionSpace.isClosed D c hOpen hπ hA σ hσ ω
    hsmooth hcalc rho hN hrho R level hL).isCompletelyMetrizableSpace

end Langlands.KazhdanPatterson
