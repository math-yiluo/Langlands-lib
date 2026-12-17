import Langlands.Endoscopy.GenericIntertwining.BlockModels
import Langlands.Endoscopy.GenericIntertwining.WeylProduct
import Langlands.Cohomology.Continuous.InnerConjugation
import Langlands.Representation.Plancherel.StandardIntertwiningGroupTransport

/-! # Block intertwining operators on the Weyl quotient -/

noncomputable section

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

namespace Langlands.Endoscopy.GenericIntertwining.BlockModels

open GeneralLinear NormalizedIntertwining NormalizedIntertwining.Unnormalized

universe u v

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)

local instance blockWeyl_fieldTopology : TopologicalSpace F.Carrier := F.canonicalTopologicalData.topology
local instance blockWeyl_fieldValuativeRel : ValuativeRel F.Carrier := F.canonicalTopologicalData.valuativeRel
local instance blockWeyl_fieldLocal : IsNonarchimedeanLocalField F.Carrier := F.canonicalTopologicalData.localField
local instance blockWeyl_fieldTopologicalRing : IsTopologicalRing F.Carrier := isTopologicalRing F.canonicalTopologicalData
local instance blockWeyl_fieldT2 : T2Space F.Carrier := F.canonicalTopologicalData.fieldT2
local instance blockWeyl_glLocallyCompact (n : ℕ) : LocallyCompactSpace (GeneralLinear n F.Carrier) :=
  F.canonicalTopologicalData.generalLinearLocallyCompactSpace n
local instance blockWeyl_glNonarchimedean (n : ℕ) : NonarchimedeanGroup (GeneralLinear n F.Carrier) :=
  F.canonicalTopologicalData.generalLinearNonarchimedean n

variable {N : ℕ} (B : BlockShape N) (σ : Equiv.Perm (Fin B.length))

open MeasureTheory Plancherel Plancherel.StandardIntertwining
  HarmonicAnalysis.SmoothWeakIntegral

local notation "Q" => QuotientSpace (U := B.unipotentSubgroup F.Carrier) (targetRadical F B σ)
local notation "w" => Lift.rep (weyl F B σ)

/-- Conjugate the Weyl quotient back into the source block coordinates. -/
def quotientConj : (weyl F B σ).domain ≃ₜ Q :=
  ambientEquivQuotient (Continuous.innerConjugationEquiv w⁻¹)
    (fun _ => Iff.rfl) (fun x => by
      rw [Continuous.innerConjugationEquiv_apply, inv_inv]
      exact targetRadical_conj_iff F B σ x)

theorem quotientConj_mk (y : (standard F (permutedShape B σ)).N) :
    quotientConj F B σ (Quotient.mk _ y) = Quotient.mk _
      (⟨w⁻¹ * y.val * w, (targetRadical_conj_iff F B σ y.val).mp y.property⟩ : targetRadical F B σ) := by
  unfold quotientConj
  rw [ambientEquivQuotient_mk]
  apply congrArg (Quotient.mk _)
  apply Subtype.ext
  change w⁻¹ * y.val * (w⁻¹)⁻¹ = _
  rw [inv_inv]

variable [MeasurableSpace F.Carrier] (μ : Measure F.Carrier)

/-- The specified pushforward from inversion coordinates, transported to the
quotient in the definition of the Weyl integral. -/
def weylMeasure :
    letI : MeasurableSpace (weyl F B σ).domain := borel _
    Measure (weyl F B σ).domain :=
  letI : MeasurableSpace Q := borel _
  letI : MeasurableSpace (weyl F B σ).domain := borel _
  (inversionMeasure F.canonicalTopologicalData B μ σ).map (quotientConj F B σ).symm

variable (π : Blocks.{u, v} F.canonicalTopologicalData B) (s : Fin B.length → ℂ)

/-- The unnormalized integral with the tensor permutation removed realizes
the Weyl integral for the pinned representative and the transported measure. -/
theorem operator_realizes
    {J : InducedMap F.canonicalTopologicalData B π s (permutedBlocks σ π) (permutedParameter σ s)}
    (hJ : IsIntertwiningIntegral μ σ π s J) :
    letI : MeasurableSpace (weyl F B σ).domain := borel _
    (weyl F B σ).Realizes (leviAction F B π s) (weylMeasure F B σ μ) (operator F B σ π s J) := by
  let _ : MeasurableSpace Q := borel _
  let _ : MeasurableSpace (weyl F B σ).domain := borel _
  have : BorelSpace Q := ⟨rfl⟩
  have : BorelSpace (weyl F B σ).domain := ⟨rfl⟩
  intro f g
  obtain ⟨f, rfl⟩ := (source F B π s).toLinearEquiv.surjective f
  let H : Q → BlockTensor F.canonicalTopologicalData B π := integrand B.generalSemidirectDecomposition (B.isClosed_unipotentSubgroup F.Carrier)
    (targetRadical F B σ) (embeddedInducing F.canonicalTopologicalData B π s)
    (w⁻¹ * g) (toLeviTwisted f)
  refine ⟨fun q => H (quotientConj F B σ q), ?_, ?_⟩
  · intro y
    dsimp only
    erw [quotientConj_mk F B σ y]
    erw [source_eval F B π s f]
    change inducedEval f (w⁻¹ * y.val * w * (w⁻¹ * g)) = inducedEval f _
    rw [mul_assoc, mul_inv_cancel_left]
  · have h := operator_integral F B σ π s μ hJ f (w⁻¹ * g)
    dsimp only at h
    rw [mul_inv_cancel_left] at h
    apply (hasIntegral_map_equiv_iff (ρ := leviAction F B π s)
      (quotientConj F B σ).symm.toMeasurableEquiv
      (inversionMeasure F.canonicalTopologicalData B μ σ) _ _).mpr
    have he (x : Q) : quotientConj F B σ ((quotientConj F B σ).symm.toMeasurableEquiv x) = x :=
      (quotientConj F B σ).apply_symm_apply x
    simp only [he]
    exact h

end Langlands.Endoscopy.GenericIntertwining.BlockModels
