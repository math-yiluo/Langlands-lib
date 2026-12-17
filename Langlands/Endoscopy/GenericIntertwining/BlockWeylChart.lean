import Langlands.Endoscopy.GenericIntertwining.BlockWeylIntegral
import Langlands.Representation.NormalizedIntertwining.UnnormalizedQuotientMeasure

/-! # Inversion coordinates for the GL Weyl quotient -/

noncomputable section

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

namespace Langlands.Endoscopy.GenericIntertwining.BlockModels

open GeneralLinear NormalizedIntertwining NormalizedIntertwining.Unnormalized

universe u

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)

local instance blockChart_fieldTopology : TopologicalSpace F.Carrier := F.canonicalTopologicalData.topology
local instance blockChart_fieldValuativeRel : ValuativeRel F.Carrier := F.canonicalTopologicalData.valuativeRel
local instance blockChart_fieldLocal : IsNonarchimedeanLocalField F.Carrier := F.canonicalTopologicalData.localField
local instance blockChart_fieldTopologicalRing : IsTopologicalRing F.Carrier := isTopologicalRing F.canonicalTopologicalData
local instance blockChart_fieldT2 : T2Space F.Carrier := F.canonicalTopologicalData.fieldT2
local instance blockChart_glLocallyCompact (n : ℕ) : LocallyCompactSpace (GeneralLinear n F.Carrier) :=
  F.canonicalTopologicalData.generalLinearLocallyCompactSpace n
local instance blockChart_glNonarchimedean (n : ℕ) : NonarchimedeanGroup (GeneralLinear n F.Carrier) :=
  F.canonicalTopologicalData.generalLinearNonarchimedean n

variable {N : ℕ} (B : BlockShape N) (σ : Equiv.Perm (Fin B.length))

open MeasureTheory Plancherel.StandardIntertwining Geometric

local instance blockChart_secondCountable : SecondCountableTopology F.Carrier :=
  LocalFieldTopology.secondCountableTopology F.Carrier

local notation "Q" => QuotientSpace (U := B.unipotentSubgroup F.Carrier) (targetRadical F B σ)
local notation "X" => InversionCoordinates B σ → F.Carrier

/-- The coordinates of the inversions index a global chart of the Weyl quotient. -/
def weylChart : (X) ≃ₜ (weyl F B σ).domain :=
  let reindex : (X) ≃ₜ (InversionRoot (B.blockPermutation σ⁻¹) → F.Carrier) :=
    { toEquiv := (inversionCoordinatesEquiv B σ).arrowCongr (Equiv.refl F.Carrier)
      continuous_toFun := continuous_pi fun _ => continuous_apply _
      continuous_invFun := continuous_pi fun _ => continuous_apply _ }
  reindex.trans <| (inversionCoordinates (B.blockPermutation σ⁻¹)).symm.trans <|
    (inversionQuotientChart F B σ).trans (quotientConj F B σ).symm

theorem weylChart_eq (x : X) :
    weylChart F B σ x = (quotientConj F B σ).symm (inversionQuotientPoint B σ x) := by
  rw [inversionQuotientPoint_eq F B σ x]
  rfl

theorem weylChart_apply (x : X) :
    weylChart F B σ x = Quotient.mk _
      (⟨inversionRadical B σ x, inversionRadical_mem σ x⟩ : (standard F (permutedShape B σ)).N) := by
  apply (quotientConj F B σ).injective
  rw [weylChart_eq, Homeomorph.apply_symm_apply]
  rfl

/-- Take the unique inversion-radical representative in each left coset. -/
def weylSection (q : (weyl F B σ).domain) : (standard F (permutedShape B σ)).N :=
  ⟨inversionRadical B σ ((weylChart F B σ).symm q), inversionRadical_mem σ _⟩

theorem weylSection_mk (q : (weyl F B σ).domain) :
    Quotient.mk _ (weylSection F B σ q) = q := by
  exact (weylChart_apply F B σ ((weylChart F B σ).symm q)).symm.trans
    ((weylChart F B σ).apply_symm_apply q)

variable [MeasurableSpace F.Carrier] [BorelSpace F.Carrier] (μ : Measure F.Carrier)

theorem measurePreserving_weylChart :
    letI : MeasurableSpace (weyl F B σ).domain := borel _
    MeasurePreserving (weylChart F B σ) (Measure.pi fun _ => μ) (weylMeasure F B σ μ) := by
  let _ : MeasurableSpace Q := borel _
  have : BorelSpace Q := ⟨rfl⟩
  let _ : MeasurableSpace (weyl F B σ).domain := borel _
  have : BorelSpace (weyl F B σ).domain := ⟨rfl⟩
  have he : inversionQuotientPoint (F := F) B σ = (quotientConj F B σ) ∘ (weylChart F B σ) := by
    funext x
    simp only [Function.comp_apply, weylChart_eq, Homeomorph.apply_symm_apply]
  refine ⟨(weylChart F B σ).continuous.measurable, ?_⟩
  change _ = ((Measure.pi fun _ => μ).map (inversionQuotientPoint B σ)).map (quotientConj F B σ).symm
  have hm : Measurable (inversionQuotientPoint (F := F) B σ) := by
    rw [he]
    exact ((quotientConj F B σ).continuous.comp (weylChart F B σ).continuous).measurable
  rw [Measure.map_map (quotientConj F B σ).symm.continuous.measurable hm]
  exact congrArg (fun f : (X) → (weyl F B σ).domain => (Measure.pi fun _ => μ).map f)
    (funext (weylChart_eq F B σ))

theorem measurePreserving_weylChart_symm :
    letI : MeasurableSpace (weyl F B σ).domain := borel _
    MeasurePreserving (weylChart F B σ).symm (weylMeasure F B σ μ) (Measure.pi fun _ => μ) := by
  let _ : MeasurableSpace (weyl F B σ).domain := borel _
  have : BorelSpace (weyl F B σ).domain := ⟨rfl⟩
  exact MeasurePreserving.symm (weylChart F B σ).toMeasurableEquiv
    (measurePreserving_weylChart F B σ μ)

theorem sigmaFinite_weylMeasure [SigmaFinite μ] :
    letI : MeasurableSpace (weyl F B σ).domain := borel _
    SigmaFinite (weylMeasure F B σ μ) := by
  let _ : MeasurableSpace (weyl F B σ).domain := borel _
  exact (measurePreserving_weylChart_symm F B σ μ).sigmaFinite

end Langlands.Endoscopy.GenericIntertwining.BlockModels
