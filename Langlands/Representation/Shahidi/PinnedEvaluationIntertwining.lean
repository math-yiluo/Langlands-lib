import Langlands.Representation.NormalizedIntertwining.CocycleAdjacentTwoBlock
import Langlands.Representation.NormalizedIntertwining.CocycleShahidiSource
import Langlands.Representation.NormalizedIntertwining.InversionIntegralCoordinates
import Langlands.Representation.NormalizedIntertwining.UnnormalizedExistenceProof
import Langlands.Representation.Shahidi.IntertwiningPadic

/-! # The convergent standard intertwiner in the two-block Shahidi model -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Shahidi

open GeneralLinear HarmonicAnalysis MeasureTheory NormalizedIntertwining RankinSelberg

universe uF uV

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p)

local notation "T₀" => F.canonicalTopologicalData

private local instance : TopologicalSpace F.Carrier := F.canonicalTopologicalData.topology
private local instance : ValuativeRel F.Carrier := F.canonicalTopologicalData.valuativeRel
private local instance : IsNonarchimedeanLocalField F.Carrier := F.canonicalTopologicalData.localField
private local instance : MeasurableSpace F.Carrier := borel F.Carrier
private local instance : BorelSpace F.Carrier := ⟨rfl⟩

variable {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
  (π₀ : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear m F.Carrier))
  (π₁ : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear n F.Carrier))

local notation "B₀" => twoBlocks m n hm hn
local notation "πs" => Classification.twoBlockFactors hm hn π₀ π₁
local notation "τ" => Equiv.swap (0 : Fin 2) 1

private def balancedUntwistedTensorEquiv (s : ℂ) :
    (blockTensorRepresentation T₀ B₀ πs).Equiv
      (pairRepresentation hm hn π₀.representation π₁.representation) :=
  Representation.Equiv.mk (balancedShahidiSourceTensorEquiv T₀ hm hn π₀ π₁ s) (by
    intro l
    apply PiTensorProduct.ext
    apply MultilinearMap.ext
    intro v
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply]
    change balancedShahidiSourceTensorEquiv T₀ hm hn π₀ π₁ s
        (blockTensorRepresentation T₀ B₀ πs l (PiTensorProduct.tprod ℂ v)) =
      pairRepresentation hm hn π₀.representation π₁.representation l
        (balancedShahidiSourceTensorEquiv T₀ hm hn π₀ π₁ s (PiTensorProduct.tprod ℂ v))
    rw [blockTensorRepresentation, BlockShape.blockTensor_tprod,
      balancedShahidiSourceTensorEquiv_tprod, balancedShahidiSourceTensorEquiv_tprod]
    exact (blockTensor_pairTensor hm hn π₀.representation π₁.representation l
      (v 0) (v 1)).symm)

set_option maxHeartbeats 2400000 in
/-- The weak integral for the signed standard intertwiner gives the unsigned
Shahidi integral. The sign is the value of the first block central character
on the sign of the Weyl lift. -/
theorem hasIntertwiningIntegral_of_balanced (ν : AdditiveHaarMeasure F.Carrier)
    [SigmaFinite ν.measure]
    {ω₀ ω₁ : F.Carrierˣ →* ℂˣ}
    (hω₀ : Classification.HasGLCentralCharacter F.Carrier m π₀.representation ω₀)
    (hω₁ : Classification.HasGLCentralCharacter F.Carrier n π₁.representation ω₁)
    (s : ℂ)
    {A : InducedMap T₀ B₀ πs (balancedTwoBlockParameter s)
      (permutedBlocks (T := T₀) (B := B₀) τ πs)
        (permutedParameter (B := B₀) τ (balancedTwoBlockParameter s))}
    (hA : IsIntertwiningIntegral (T := T₀) (B := B₀) ν.measure τ πs
      (balancedTwoBlockParameter s) A)
    (f : induced T₀ B₀ πs (balancedTwoBlockParameter s)) :
    HasIntertwiningIntegral m n (pairRepresentation hm hn π₀.representation π₁.representation)
      (rectangularMeasure ν n m)
      (F.canonicalTopologicalData.shahidiSourceEval hm hn s π₀.representation π₁.representation
        (balancedShahidiSourceEquiv T₀ hm hn π₀ π₁ s f))
      (fun g => ((ω₀ (-1) : ℂ) ^ n)⁻¹ • pairFlip.symm
        (F.canonicalTopologicalData.shahidiTargetEval hm hn s π₀.representation π₁.representation
          (balancedShahidiTargetEquiv T₀ hm hn π₀ π₁ s (A f)) g)) := by
  let ω : Fin 2 → (F.Carrierˣ →* ℂˣ) := ![ω₀, ω₁]
  have hω : ∀ i, Classification.HasScalarCharacter (πs i).representation GeneralLinear.scalar
      (ω i) := by
    intro i
    fin_cases i
    · exact hω₀
    · exact hω₁
  let s' := balancedTwoBlockParameter s
  let c : ℂ := (ω₀ (-1) : ℂ) ^ n
  let θ := balancedUntwistedTensorEquiv F hm hn π₀ π₁ s
  let h : (0 : Fin 2).val + 1 = (1 : Fin 2).val := rfl
  let e := adjacentRectangle B₀ (F := F) h
  let eval := inducedEval (T := T₀) (B := B₀) (π := πs) (s := s') f
  intro g
  let v := (tensorReindex (T := T₀) (B := B₀) πs τ).symm
    (inducedEval (T := T₀) (B := permutedShape B₀ τ) (π := permutedBlocks τ πs)
      (s := permutedParameter (B := B₀) τ s') (A f) g)
  have hrect : SmoothWeakIntegral.HasIntegral (blockTensorRepresentation T₀ B₀ πs)
      (rectangularMeasure ν n m)
      (fun Y => eval ((weylRepresentative B₀ τ)⁻¹ * adjacentRectangleRadical B₀ h Y * g)) v := by
    apply (SmoothWeakIntegral.hasIntegral_measurePreserving_equiv_iff e
      (measurePreserving_adjacentRectangle B₀ ν h) _ _).mpr
    have he (x : InversionCoordinates B₀ τ → F.Carrier) :
        adjacentRectangleRadical B₀ h (e x) = inversionRadical B₀ τ x := by
      unfold adjacentRectangleRadical
      apply congrArg (inversionRadical (F := F) B₀ τ)
      funext a
      change x ((adjacentInversionCoordinates B₀ h).symm (adjacentInversionCoordinates B₀ h a)) = x a
      rw [Equiv.symm_apply_apply]
    have hi := (isIntertwiningIntegral_iff_coordinates (B := B₀) (π := πs) (s := s') T₀ τ
      ν.measure A).mp hA f g
    simpa only [Function.comp_apply, he, eval, v, tensorReindex] using! hi
  let ev := intertwiningIntegrand m n g eval
  have hsign (Y : Matrix (Fin n) (Fin m) F.Carrier) :
      eval ((weylRepresentative B₀ τ)⁻¹ * adjacentRectangleRadical B₀ h Y * g) = c • ev Y := by
    rw [mul_assoc]
    have hlift := inducedEval_adjacentLift_inv_mul T₀ B₀ (i := (0 : Fin 2)) (j := (1 : Fin 2))
      h πs hω s' f (adjacentRectangleRadical B₀ h Y * g)
    rw [prod_adjacentLiftSigns, permutation_twoBlocks_swap_inv hm hn] at hlift
    refine hlift.trans (congrArg (fun x => c • eval x) ?_)
    exact (mul_assoc _ _ _).symm.trans (congrArg (fun u => blockWeyl m n F.Carrier * u * g)
      (adjacentRectangleRadical_twoBlocks hm hn Y))
  rw [funext hsign] at hrect
  have hc : c ≠ 0 := pow_ne_zero _ (Units.ne_zero _)
  have hcancel : c⁻¹ • (fun Y => c • ev Y) = ev := by
    funext Y
    simp only [Pi.smul_apply, smul_smul, inv_mul_cancel₀ hc, one_smul]
  have hscaled := hrect.smul c⁻¹
  rw [hcancel] at hscaled
  have hmap := hscaled.map θ.toIntertwiningMap
  have htgt : balancedShahidiSourceTensorEquiv T₀ hm hn π₀ π₁ s v =
      pairFlip.symm (F.canonicalTopologicalData.shahidiTargetEval hm hn s π₀.representation π₁.representation
        (balancedShahidiTargetEquiv T₀ hm hn π₀ π₁ s (A f)) g) := by
    apply pairFlip.injective
    rw [LinearEquiv.apply_symm_apply, balancedShahidiTargetEquiv_eval,
      ← balancedShahidiTargetTensorEquiv_reindex T₀ hm hn π₀ π₁ s v]
    congr 1
    exact (tensorReindex (T := T₀) (B := B₀) πs τ).apply_symm_apply _
  convert hmap using 1
  · funext Y
    exact balancedShahidiSourceEquiv_eval T₀ hm hn π₀ π₁ s f _
  · rw [map_smul]
    exact congrArg (fun w => c⁻¹ • w) htgt.symm

set_option maxHeartbeats 1600000 in
/-- The source weak-integral domain is full on a common right half-plane. -/
theorem shahidiSourceDomain_eq_top_of_irreducible
    (ψ : UnitaryAdditiveCharacter F.Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar T₀ ψ) [SigmaFinite ν.val.measure]
    {ω₀ ω₁ : F.Carrierˣ →* ℂˣ}
    (hω₀ : Classification.HasGLCentralCharacter F.Carrier m π₀.representation ω₀)
    (hω₁ : Classification.HasGLCentralCharacter F.Carrier n π₁.representation ω₁)
    (h₀ : Representation.IsIrreducible π₀.representation ∧ π₀.IsAdmissible)
    (h₁ : Representation.IsIrreducible π₁.representation ∧ π₁.IsAdmissible) :
    ∃ a : ℝ, ∀ s : ℂ, a < s.re →
      F.canonicalTopologicalData.shahidiSourceDomain hm hn s π₀.representation π₁.representation
        (rectangularMeasure ν.val n m) = ⊤ := by
  have hπ : ∀ i : Fin (B₀).length,
      Representation.IsIrreducible (πs i).representation ∧ (πs i).IsAdmissible := by
    intro i
    fin_cases i
    · exact h₀
    · exact h₁
  obtain ⟨P, a, hP⟩ := unnormalizedPresentationExistence_proof.{uF, uV} p F ψ ν (m + n) B₀ πs hπ τ
  refine ⟨a, fun s hs => eq_top_iff.mpr fun f _ => ?_⟩
  have hi : ∀ ij ∈ permutationInversions 2 τ,
      a < (balancedTwoBlockParameter s ij.1 - balancedTwoBlockParameter s ij.2).re := by
    intro ij hij
    have hinv : permutationInversions 2 τ = {((0 : Fin 2), (1 : Fin 2))} := by decide
    rw [hinv, Finset.mem_singleton] at hij
    subst ij
    change a < (s / 2 - -(s / 2)).re
    rwa [show s / 2 - -(s / 2) = s by ring]
  let e := balancedShahidiSourceEquiv T₀ hm hn π₀ π₁ s
  let f' := e.symm f
  have hf := hasIntertwiningIntegral_of_balanced F hm hn π₀ π₁ ν.val hω₀ hω₁ s
    (hP (balancedTwoBlockParameter s) hi).2 f'
  have he : e f' = f := e.apply_symm_apply f
  rw [he] at hf
  exact mem_intertwiningDomain.mpr ⟨_, hf⟩

end Langlands.Shahidi
