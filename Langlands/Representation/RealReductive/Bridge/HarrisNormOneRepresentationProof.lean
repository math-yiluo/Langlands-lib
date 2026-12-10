import Langlands.Representation.RealReductive.AdmissibleFiniteVectorsSmoothProof
import Langlands.Representation.RealReductive.Bridge.HarrisNormOneRepresentationStatement
import Langlands.Representation.RealReductive.Bridge.HarrisSimilitudeBridgeProof
import Langlands.Representation.RealReductive.HarishChandraModuleExistsProof

/-! # Representation and trace comparison on the Harris norm-one group -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false

open NumberField MeasureTheory Langlands.Archimedean
open Langlands.Shimura Langlands.Shimura.KottwitzReal

namespace Langlands.RealReductive.Bridge

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w h

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "G₁" => ↥(normOne σ)
local notation "R" => harrisSimilitude D C
local notation "S" => harrisNormOneRealReductive D C

/-- Restriction to the norm-one group preserves admissibility and the
finite vectors, and Haar transport preserves traces. -/
theorem harrisNormOneRepresentation :
    HarrisNormOneRepresentationStatement.{u,v,w,h} D C := by
  let : Module.Finite ℚ A := D.finite_rat
  let hR := isInnerType_harrisSimilitude D C
  refine ⟨?_, ?_⟩
  · intro _ _ μ hμ
    let : μ.IsHaarMeasure := hμ
    exact (harrisNormOneSectionEquiv D C).isHaarMeasure_map μ
  intro P
  let π := harrisHilbertRepresentation D C P
  let V := harrisNormOneHilbertRepresentation D C P
  refine ⟨?_, ?_⟩
  · intro _ _ μ f F c hf
    let e := (harrisNormOneSectionEquiv D C).toHomeomorph.toMeasurableEquiv
    unfold HasTraceOn HasIntegratedOperator RealRepresentation.HasTrace
    refine exists_congr fun T => and_congr Iff.rfl (and_congr Iff.rfl (forall_congr' fun x => ?_))
    let B : (S).zeroGroup → P.Space := fun g => f g • V.action g x
    have hB : B ∘ e = fun g : G₁ => F g • P.action g x := by
      funext g
      change f (harrisNormOneSectionEquiv D C g) • P.action (g : G) x = F g • P.action g x
      rw [hf g]
    change (Integrable B (Measure.map e μ) ∧ T x = ∫ g, B g ∂(Measure.map e μ)) ↔ _
    rw [integrable_map_equiv e B, integral_map_equiv e B]
    change (Integrable (B ∘ e) μ ∧ T x = ∫ g, (B ∘ e) g ∂μ) ↔ _
    rw [hB]
    rfl
  intro χ hχ
  let splitχ := χ.comp (Subgroup.inclusion ((R).splitComponent_le_center hR))
  have hsplit (a : (R).splitComponent) (x : π.Space) :
      π.action a x = (splitχ a : ℂ) • x :=
    hχ (Subgroup.inclusion ((R).splitComponent_le_center hR) a) x
  let scalarHom : positiveRealScalars →* Subgroup.center G :=
    { toFun := fun r => scalarCentral σ r.val
      map_one' := Subtype.ext (map_one (scalarPoint σ))
      map_mul' := fun r s => Subtype.ext (map_mul (scalarPoint σ) r.val s.val) }
  obtain ⟨admissible, _, finitePart⟩ :=
    (harrisSimilitudeBridge.{u,v,w,h,h} D C).2.2.2
  have hadm : Archimedean.IsAdmissible π.action (R).maximalCompact :=
    admissible π ⟨splitχ, hsplit⟩ P.admissible
  have hadmV : IsAdmissibleLC V.action (S).maximalCompact :=
    ((R).isAdmissible_iff_restrict hR π).mp hadm
  have hfinite := (finitePart P ⟨χ.comp scalarHom, fun r x => hχ (scalarHom r) x⟩).1
  refine ⟨hadmV, ?_, ?_⟩
  · intro x
    rw [← hfinite x, harishChandraSpace_eq_kFiniteVectors S V.toFrechet hadmV,
      harishChandraSpace_eq_kFiniteVectors R π.toFrechet hadm]
    refine Iff.trans (mem_kFiniteVectors_iff V.toFrechet.linearRepresentation (S).maximalCompact x)
      (Iff.trans ?_ (mem_kFiniteVectors_iff π.toFrechet.linearRepresentation (R).maximalCompact x).symm)
    have horbit :
        Set.range (fun k : (S).maximalCompact => V.action k x) =
          Set.range (fun k : (R).maximalCompact => π.action k x) := by
      let e := (R).maximalCompactEquiv hR
      exact e.surjective.range_comp (fun k : (R).maximalCompact => π.action k x)
    change FiniteDimensional ℂ (Submodule.span ℂ
        (Set.range fun k : (S).maximalCompact => V.action k x)) ↔
      FiniteDimensional ℂ (Submodule.span ℂ
        (Set.range fun k : (R).maximalCompact => π.action k x))
    rw [horbit]
    rfl
  · have hirrV : V.IsIrreducible := by
      apply ((R).isIrreducible_iff_restrict hR splitχ⁻¹ π ?_).mp P.irreducible
      intro a x
      simpa only [MonoidHom.inv_apply, Units.val_inv_eq_inv_val, inv_inv] using hsplit a x
    obtain ⟨ρ, dπ, hHC⟩ := harishChandraModuleExists (SimilitudeAmbient A) (R).zeroGroup S V.toFrechet
    refine ⟨ρ, dπ, hHC, ?_⟩
    have hirr := (isTopologicallyIrreducibleLC_iff_isIrreducibleGKModule hadmV hHC).mp hirrV
    let W := GKStableSubspaces ρ dπ
    let extremes : Bool → W := fun b => cond b ⊤ ⊥
    have hsurj : Function.Surjective extremes := by
      intro U
      rcases hirr.2 U.val U.prop.1 U.prop.2 with hbot | htop
      · exact ⟨false, Subtype.ext hbot.symm⟩
      · exact ⟨true, Subtype.ext htop.symm⟩
    let : Finite W := Finite.of_surjective extremes hsurj
    change WellFoundedLT W ∧ WellFoundedGT W
    exact ⟨Finite.to_wellFoundedLT, Finite.to_wellFoundedGT⟩

end Langlands.RealReductive.Bridge
