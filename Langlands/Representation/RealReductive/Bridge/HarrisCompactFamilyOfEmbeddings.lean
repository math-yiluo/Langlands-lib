import Langlands.Representation.RealReductive.Bridge.HarishChandraOrthogonalSum
import Langlands.Representation.RealReductive.Bridge.HarrisSimilitudeRepresentationBridgeProof
import Langlands.Representation.RealReductive.Bridge.HarrisSimilitudeGroupProof
import Langlands.Shimura.PEL.HarrisCompactFamilyCentralTransfer
import Langlands.Shimura.PEL.HarrisKottwitzNormOneHilbert

/-! # Compact equivalences of Harris families from orthogonal decompositions -/

noncomputable section

open MeasureTheory
open scoped InnerProductSpace

set_option autoImplicit false

namespace Langlands.RealReductive.Bridge

open Langlands.Shimura Langlands.Shimura.KottwitzReal SimilitudeAmbient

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
local notation "R" => harrisSimilitude D C
local notation "K∞" => D.archimedeanCentralizer C

/-- The finite part of a Harris representation with a central character is the
Harish-Chandra space of its Hilbert representation (clause (iii) of the similitude bridge). -/
theorem RealRepresentation.mem_harishChandraSpace_iff_of_hasCentralCharacter
    (P : RealRepresentation.{u,v,w,h} D C) {χ : Subgroup.center G →* ℂˣ}
    (hχ : KottwitzReal.HasCentralCharacter σ P.linearAction χ) (x : P.Space) :
    letI : Module.Finite ℚ A := D.finite_rat
    x ∈ harishChandraSpace R (harrisHilbertRepresentation D C P).toFrechet ↔
      x ∈ P.finitePart.toSubmodule :=
  ((harrisSimilitudeRepresentationBridge.{u,v,w,h,h} D C).2.2 P
    ⟨positiveScalarCharacter σ χ, fun r x => hχ (scalarCentral σ r.val) x⟩).1 x

/-- The finite parts of a family of Harris representations with one central character are the
Harish-Chandra spaces of their Hilbert representations
(`RealRepresentation.mem_harishChandraSpace_iff_of_hasCentralCharacter`). -/
def harrisFinitePartEquiv {ι : Type*} (Q : ι → RealRepresentation.{u,v,w,h} D C)
    {χ : Subgroup.center G →* ℂˣ} (hQ : ∀ i, KottwitzReal.HasCentralCharacter σ (Q i).linearAction χ) :
    letI : Module.Finite ℚ A := D.finite_rat
    (∀ i, (Q i).finitePart.toSubmodule) ≃ₗ[ℂ]
      ∀ i, harishChandraSpace R (harrisHilbertRepresentation D C (Q i)).toFrechet :=
  letI : Module.Finite ℚ A := D.finite_rat
  { toFun := fun x i =>
      ⟨(x i).1, (RealRepresentation.mem_harishChandraSpace_iff_of_hasCentralCharacter D C
        (Q i) (hQ i) (x i).1).2 (x i).2⟩
    invFun := fun y i =>
      ⟨(y i).1, (RealRepresentation.mem_harishChandraSpace_iff_of_hasCentralCharacter D C
        (Q i) (hQ i) (y i).1).1 (y i).2⟩
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

@[simp] theorem coe_harrisFinitePartEquiv_apply {ι : Type*}
    (Q : ι → RealRepresentation.{u,v,w,h} D C) {χ : Subgroup.center G →* ℂˣ}
    (hQ : ∀ i, KottwitzReal.HasCentralCharacter σ (Q i).linearAction χ)
    (x : ∀ i, (Q i).finitePart.toSubmodule) (i : ι) :
    (harrisFinitePartEquiv D C Q hQ x i).1 = (x i).1 :=
  rfl

@[simp] theorem coe_harrisFinitePartEquiv_symm_apply {ι : Type*}
    (Q : ι → RealRepresentation.{u,v,w,h} D C) {χ : Subgroup.center G →* ℂˣ}
    (hQ : ∀ i, KottwitzReal.HasCentralCharacter σ (Q i).linearAction χ)
    (y : letI : Module.Finite ℚ A := D.finite_rat
      ∀ i, harishChandraSpace R (harrisHilbertRepresentation D C (Q i)).toFrechet) (i : ι) :
    ((harrisFinitePartEquiv D C Q hQ).symm y i).1 = (y i).1 :=
  rfl

/-- **Compact equivalence from orthogonal decompositions.** Let the Harris representations
`Q i` (resp. `Q' j`) with one central character be the summands of finite orthogonal
decompositions, by isometric intertwining embeddings, of Hilbert representations `π`
(resp. `π'`) of `G`, admissible for the maximal compact subgroup `K` of
`harrisSimilitude D C`. A linear equivalence `π ≃ π'` commuting with `K` gives an equivalence
of the sums of the finite parts of the `Q i` and of the `Q' j` commuting with `K∞`. -/
theorem harrisCompactFamilyEquivalent_of_orthogonalEmbeddings {ι κ : Type*} [Fintype ι]
    [Fintype κ] (Q : ι → RealRepresentation.{u,v,w,h} D C)
    (Q' : κ → RealRepresentation.{u,v,w,h} D C) {χ : Subgroup.center G →* ℂˣ}
    (hQ : ∀ i, KottwitzReal.HasCentralCharacter σ (Q i).linearAction χ)
    (hQ' : ∀ j, KottwitzReal.HasCentralCharacter σ (Q' j).linearAction χ)
    {π π' : HilbertRepresentation G}
    (e : ∀ i, (Q i).Space →ₗᵢ[ℂ] π.Space)
    (he : ∀ i (g : G) x, e i ((Q i).action g x) = π.action g (e i x))
    (horth : ∀ i i', i ≠ i' → ∀ x y, ⟪e i x, e i' y⟫_ℂ = 0)
    (hspan : (⨆ i, LinearMap.range (e i).toLinearMap) = ⊤)
    (e' : ∀ j, (Q' j).Space →ₗᵢ[ℂ] π'.Space)
    (he' : ∀ j (g : G) x, e' j ((Q' j).action g x) = π'.action g (e' j x))
    (horth' : ∀ j j', j ≠ j' → ∀ x y, ⟪e' j x, e' j' y⟫_ℂ = 0)
    (hspan' : (⨆ j, LinearMap.range (e' j).toLinearMap) = ⊤)
    (T : π.Space ≃ₗ[ℂ] π'.Space) :
    letI : Module.Finite ℚ A := D.finite_rat
    (∀ (k : RealReductiveGroup.maximalCompact R) x, T (π.action k x) = π'.action k (T x)) →
    Langlands.Archimedean.IsAdmissible π.action (RealReductiveGroup.maximalCompact R) →
    Langlands.Archimedean.IsAdmissible π'.action (RealReductiveGroup.maximalCompact R) →
    HarrisCompactFamilyEquivalent D C Q Q' := by
  let : Module.Finite ℚ A := D.finite_rat
  intro hT h₁' h₂'
  have h₁ : IsAdmissibleLC π.action (RealReductiveGroup.maximalCompact R) := h₁'
  have h₂ : IsAdmissibleLC π'.action (RealReductiveGroup.maximalCompact R) := h₂'
  let τ : ι → HilbertRepresentation G := fun i => harrisHilbertRepresentation D C (Q i)
  let τ' : κ → HilbertRepresentation G := fun j => harrisHilbertRepresentation D C (Q' j)
  let fQ := harrisFinitePartEquiv D C Q hQ
  let fQ' := harrisFinitePartEquiv D C Q' hQ'
  let eτ : ∀ i, (τ i).Space →ₗᵢ[ℂ] π.Space := e
  let eτ' : ∀ j, (τ' j).Space →ₗᵢ[ℂ] π'.Space := e'
  have heτ : ∀ i (g : G) x, eτ i ((τ i).action g x) = π.action g (eτ i x) := he
  have heτ' : ∀ j (g : G) x, eτ' j ((τ' j).action g x) = π'.action g (eτ' j x) := he'
  have horthτ : ∀ i i', i ≠ i' → ∀ x y, ⟪eτ i x, eτ i' y⟫_ℂ = 0 := horth
  have horthτ' : ∀ j j', j ≠ j' → ∀ x y, ⟪eτ' j x, eτ' j' y⟫_ℂ = 0 := horth'
  have hspanτ : (⨆ i, LinearMap.range (eτ i).toLinearMap) = ⊤ := hspan
  have hspanτ' : (⨆ j, LinearMap.range (eτ' j).toLinearMap) = ⊤ := hspan'
  have key : ∀ (w : ∀ i, (Q i).finitePart.toSubmodule) (j : κ),
      ((fQ ≪≫ₗ orthogonalSumHarishChandraEquiv R eτ heτ horthτ hspanτ ≪≫ₗ
        harishChandraSpaceEquivOfCompact R T hT h₁ h₂ ≪≫ₗ
        (orthogonalSumHarishChandraEquiv R eτ' heτ' horthτ' hspanτ').symm ≪≫ₗ
        fQ'.symm) w j).1 = orthogonalComponent eτ' j (T (∑ i, eτ i (fQ w i).1)) := by
    intro w j
    simp only [LinearEquiv.trans_apply]
    change ((orthogonalSumHarishChandraEquiv R eτ' heτ' horthτ' hspanτ').symm
      (harishChandraSpaceEquivOfCompact R T hT h₁ h₂
        (orthogonalSumHarishChandraEquiv R eτ heτ horthτ hspanτ (fQ w))) j).1 = _
    rw [coe_orthogonalSumHarishChandraEquiv_symm_apply, coe_harishChandraSpaceEquivOfCompact,
      coe_orthogonalSumHarishChandraEquiv_apply]
  refine harrisCompactFamilyEquivalent_of_maximalCompact D C (harrisSimilitudeGroupBridge D C)
    Q Q' hQ hQ' (fQ ≪≫ₗ orthogonalSumHarishChandraEquiv R eτ heτ horthτ hspanτ ≪≫ₗ
      harishChandraSpaceEquivOfCompact R T hT h₁ h₂ ≪≫ₗ
      (orthogonalSumHarishChandraEquiv R eτ' heτ' horthτ' hspanτ').symm ≪≫ₗ fQ'.symm)
    fun k hk v => ?_
  funext j
  apply Subtype.ext
  refine (key _ j).trans ?_
  refine Eq.trans ?_ (congrArg ((Q' j).action k) (key v j)).symm
  have hsum : (∑ i, eτ i (fQ (fun i => (Q i).compactAction k (v i)) i).1) =
      π.action k (∑ i, eτ i (fQ v i).1) := by
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (map_sum (π.action k) _ _).symm
    exact heτ i k _
  refine (congrArg (fun x => orthogonalComponent eτ' j (T x)) hsum).trans ?_
  refine (congrArg (orthogonalComponent eτ' j) (hT ⟨k, hk⟩ _)).trans ?_
  exact orthogonalComponent_intertwines eτ' heτ' horthτ' hspanτ' j k _

end Langlands.RealReductive.Bridge
