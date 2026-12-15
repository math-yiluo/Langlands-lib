import Langlands.Representation.NormalizedIntertwining.Archimedean.RealSegmentLowestCoefficient
import Langlands.Representation.NormalizedIntertwining.Archimedean.RealSegmentTensorProjection

/-! # Tensor translation using the bottom quotient -/
set_option autoImplicit false

open Langlands.Archimedean Langlands.Archimedean.HarishChandraPair
open Langlands.RealReductive Langlands.GroupScheme.GeneralLinear Langlands.Automorphic
open Langlands.GeneralLinear Langlands.Geometric Langlands.Automorphic.ComplexPlaceParameter

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open VoganThetaParabolic UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing

open private leftTensor_intertwines untwistLine untwistLine_lie from Langlands.Representation.NormalizedIntertwining.Archimedean.RealSegmentTensorProjection
open private fixed_of_power from Langlands.Representation.RealReductive.Vogan.ZuckermanCentralSplit

private theorem centralProjectionOfQuotient {n : ℕ}
    (Q : VoganThetaParabolic (glReal n)) (W₀ W : ModuleRep.{0,0,0} Q.parabolicPair)
    (f : W.Space →ₗ[ℂ] W₀.Space) (hf : W.Intertwines W₀ f) (hs : Function.Surjective f)
    (χ : (glReal n).envelopingCenter →ₐ[ℂ] ℂ) (z : (glReal n).envelopingCenter) (hz : χ z = 1)
    (hk : KillsCovariantKernel Q W₀ W f z) (j : ℕ)
    (H₀ H : ModuleRep.{0,0,0} (glReal n).harishChandraPair)
    (hchar : ∀ (C₀ : ModuleRep.{0,0,0} Q.intermediatePair) (ε₀ : C₀.Space →ₗ[ℂ] W₀.Space),
      ModuleRep.IsRightAdjointValue Q.coinductionMap W₀ C₀ ε₀ →
        HasSpecifiedInfinitesimalCharacter (glReal n) C₀.lieAction χ)
    (h₀ : IsCohomologicallyInducedFromTwist Q.coinductionMap Q.zuckermanMap j W₀ H₀)
    (h : IsCohomologicallyInducedFromTwist Q.coinductionMap Q.zuckermanMap j W H) :
    RealSegmentCentralProjection χ H₀ H := by
  obtain ⟨C₀,ε₀,hc₀,hh₀⟩ := h₀
  obtain ⟨C,ε,hc,hh⟩ := h
  have hχ := hchar C₀ ε₀ hc₀
  have hR := connectedRealPointsInnerType _ _ (glReal n) (glRealConnectedRealPoints n)
  obtain ⟨i,q,hj,hq,_,hqj,hjq⟩ := thetaParabolicCoinductionQuotient Q W₀ W f C₀ C ε₀ ε χ
    hR hf hs hc₀ hc hχ z hz hk
  obtain ⟨a, b, ha, hb, hba, hab⟩ := zuckerman_central_split Q hR hj hq hqj hjq hh₀ hh
  refine ⟨z, a, b, hz, ha, hb, hba, hab, fun x => ⟨?_, ?_⟩⟩
  · rintro ⟨y, rfl⟩ t
    have he := lift_apply_map_of_intertwines H₀.lieAction H.lieAction a
      (fun A v => ha.2 A v) t.val y
    have hχ₀ := zuckermanInfinitesimalCharacter _ _ (glReal n) hR Q j C₀ H₀ χ hh₀ hχ
    refine ⟨1, ?_⟩
    rw [pow_one, LinearMap.sub_apply, ← he, hχ₀ t, Module.algebraMap_end_apply,
      Module.algebraMap_end_apply, map_smul, sub_self]
  · intro hx
    obtain ⟨m, hm⟩ := hx z
    rw [hz, map_one] at hm
    have hIdem (y : H.Space) : lift ℂ H.lieAction z.val (lift ℂ H.lieAction z.val y) =
        lift ℂ H.lieAction z.val y := by
      rw [← hab, LinearMap.comp_apply, LinearMap.comp_apply]
      exact congrArg a (LinearMap.congr_fun hba (b y))
    exact ⟨b x, (LinearMap.congr_fun hab x).trans (fixed_of_power _ hIdem m x hm)⟩

open UniversalEnvelopingAlgebra
variable {n p m r s k : ℕ} (B : BlockShape n)
  (E : RealSegmentStringIndex r s ≃ (Fin n ⊕ Fin k))
variable (e : Fin n → ℤ) (σ : Equiv.Perm (Fin n)) (hσ : Function.Involutive σ)
  (Q : VoganThetaParabolic (glReal n))
  (hQ : ∀ X, X ∈ Q.lie ↔ (glRealPairedLieMatrix σ hσ X).BlockTriangular (OrderDual.toDual ∘ e))
  (α : Q.levi.group.complexLieAlgebra →ₗ⁅ℂ⁆ ℂ) (c : Fin B.length → ℂ)
local notation "F" => Q.restrictCoefficient (realTranslationTensorPair n p m σ hσ)
local notation "π" => translationScalarTwist (ModuleRep.lieAction F) (α.comp Q.projection)
local notation "d" => realSegmentTranslationParabolicDiagonal e σ hσ Q hQ
local notation "I" => RealSegmentStringIndex r s
local notation "P" => @Sum.inl (Fin r) (Fin s ⊕ Fin s ⊕ Fin r)
local notation "U" => (fun j : Fin s => (Sum.inr (Sum.inl j) : I))

variable (S T : TranslationSubset n p) (pad : Fin k → ℝ) (b b' t u a' : ℝ)
local notation "V" => (fun j : Fin s => (Sum.inr (Sum.inr (Sum.inl j)) : I))
local notation "v₀" => (fun _ : Fin m => (S, T))
local notation "χ" => realPairedNormalizedCharacter σ hσ (realSegmentTranslationParameter B c v₀)

/-- Paired grading and four-string conditions for isolating the extremal line. -/
def RealSegmentQuotientData : Prop :=
  (∀ i, e (σ i) = -e i) ∧
  (∀ X : Q.lie, glRealPairedLieMatrix σ hσ (Q.levi.complexInclusion (Q.projection X)) =
    blockDiagonalPart ℂ e (glRealPairedLieMatrix σ hσ X.val)) ∧
  (∀ i j, e i = e j ↔ blockIndex B i = blockIndex B j) ∧
  (∀ i j, blockIndex B i < blockIndex B j → e j < e i) ∧
  (∀ i, α (Q.projection (d (Pi.single i 1))) = c (blockIndex B i)) ∧
  (∀ i ∈ S.val, ∀ j ∉ S.val, e i < e j) ∧ (∀ i ∈ T.val, ∀ j ∉ T.val, e j < e i) ∧
  0 < r ∧ 0 < s ∧ 0 ≤ u ∧ u ≤ t ∧ |b - b'| ≤ t - u ∧ (a' = 0 ∨ a' = m) ∧
  (m : ℝ) * p ≤ r * (m : ℝ) + s * a' ∧
  realSegmentStringBase B c E pad = realSegmentFourStrings r s (b+t+m) (b'+u+a') (b'-u-a') (b-t-m) ∧
  realSegmentStringWeight E v₀ = realSegmentFourCorrections r s m a' ∧
  StringReversesBlock B E P ∧ StringReversesBlock B E U ∧ StringReversesBlock B E V

variable (he : ∀ a, e (σ a) = -e a)
  (hProjection : ∀ X : Q.lie, glRealPairedLieMatrix σ hσ (Q.levi.complexInclusion (Q.projection X)) =
    blockDiagonalPart ℂ e (glRealPairedLieMatrix σ hσ X.val))
  (D : ModuleRep.{0,0,0} Q.parabolicPair) (j : ℕ)
  (H₀ X : ModuleRep.{0,0,0} (glReal n).harishChandraPair)

local notation "Y" => realSegmentBottomLayer (m := m) e σ hσ Q hQ S T he hProjection
local notation "hOne" => (fun _ _ h => Q.intermediateTangent_one h)

/-- The tensor projection for cohomological induction from a line, retaining
the coefficient obtained by tensoring it with the minimum-height quotient. -/
def RealSegmentQuotientProjectionStatement : Prop :=
  RealSegmentQuotientData (m := m) B E e σ hσ Q hQ α c S T pad b b' t u a' →
  Nonempty (D.Space ≃ₗ[ℂ] ℂ) → (∀ A x, D.lieAction A x = α (Q.projection A) • x) →
  IsCohomologicallyInducedFromTwist Q.coinductionMap Q.zuckermanMap j D X →
  IsCohomologicallyInducedFromTwist Q.coinductionMap Q.zuckermanMap j (D.tensorProduct Y hOne) H₀ →
  RealSegmentCentralProjection χ H₀ (X.tensorProduct (realTranslationTensorPair n p m σ hσ)
    (fun _ _ h => (show (glReal n).IsPairTangent _ _ from h).1))

set_option maxHeartbeats 2200000 in
theorem realSegmentQuotientProjection :
    RealSegmentQuotientProjectionStatement (m := m) B E e σ hσ Q hQ α c S T pad b b' t u a'
      he hProjection D j H₀ X := by
  rintro ⟨_,_,hGrade,hUpper,hα,hS,hT,hr,hs,hu,hut,hb,ha',hbudget,hbase,h₀,hP,hU,hV⟩
    ⟨l⟩ hD hX hH
  obtain ⟨_,f,hf,hfs,hker⟩ := realSegmentLowestCoefficient (m := m) e σ hσ Q hQ S T he
    hProjection hS hT
  obtain ⟨z,hz,hl⟩ := realSegmentQuotientLowering (m := m) B E e σ hσ Q hQ α c S T pad b b'
    t u a' he hProjection hGrade hUpper hα hS hT hr hs hu hut hb ha' hbudget hbase h₀ hP hU hV
  let W := D.tensorProduct F hOne
  let W₀ := D.tensorProduct Y hOne
  let a := f.lTensor D.Space
  have ha : W.Intertwines W₀ a := leftTensor_intertwines (A := Q.parabolicPair) hOne D F Y f hf
  have hfull := thetaParabolicTensor _ _ (glReal n) Q j D X (realTranslationTensorPair n p m σ hσ) hX
  refine centralProjectionOfQuotient Q W₀ W a ha (LinearMap.lTensor_surjective D.Space hfs)
    χ z hz ?_ j H₀ _ ?_ hH hfull
  · let g := untwistLine D F l
    have hnat : (untwistLine D Y l).toLinearMap.comp a = f.comp g.toLinearMap := by
      apply TensorProduct.ext'
      intro x y
      change l x • f y = f (l x • y)
      rw [map_smul]
    intro b hb' hzero
    have hcov : EnvelopingCentralLift.Covariant Q.lie π (g.toLinearMap.comp b) := by
      intro A w
      rw [LinearMap.comp_apply,hb' A w]
      exact untwistLine_lie D F l (α.comp Q.projection) hD A (b w)
    have him (w) : g.toLinearMap.comp b w ∈ LinearMap.ker (LinearMap.proj (R := ℂ) (φ := fun _ : TranslationTensorIndex n p m => ℂ) v₀) := by
      rw [← hker]
      change (f.comp g.toLinearMap) (b w) = 0
      rw [← hnat,LinearMap.comp_apply,show a (b w) = 0 from LinearMap.congr_fun hzero w,map_zero]
    have hkill := hl _ hcov him 1
    rw [one_mul] at hkill
    change g (b z.val) = 0 at hkill
    exact g.injective (hkill.trans (map_zero g).symm)
  · intro C₀ ε₀ hc₀
    exact realSegmentLowestCoinduction e σ hσ Q hQ B α c S T he hProjection hS hT W₀ C₀ ε₀
      hGrade hUpper hα (untwistLine D Y l).toLinearMap (untwistLine D Y l).injective
      (untwistLine_lie D Y l (α.comp Q.projection) hD) hc₀

#check RealSegmentQuotientProjectionStatement
end Langlands.NormalizedIntertwining.Archimedean
