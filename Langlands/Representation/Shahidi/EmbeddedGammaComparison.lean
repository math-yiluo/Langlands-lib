import Langlands.Representation.RankinSelberg.UniformRankOneTwistProof
import Langlands.Representation.Shahidi.LeviEmbeddedProduct
import Langlands.Representation.RankinSelberg.GammaModelInclusion
import Langlands.Representation.RankinSelberg.InducedWhittakerQuotient
import Langlands.Representation.Whittaker.SurjectiveCoefficientTransport
import Langlands.Representation.Smooth.Contragredient.ExactProof
import Langlands.Representation.Category.Contragredient

/-! # The signed comparison on an embedded generic second factor -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types true
namespace Langlands.Shahidi

open GeneralLinear HarmonicAnalysis MeasureTheory Parabolic RankinSelberg Whittaker

universe uF uV

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p)

local notation "T" => F.canonicalTopologicalData
private local instance fieldTopology : TopologicalSpace F.Carrier := (T).topology
private local instance fieldTopologicalRing : IsTopologicalRing F.Carrier :=
  localCoefficientGammaTopologicalRing T
private local instance fieldMeasurable : MeasurableSpace F.Carrier := borel F.Carrier
private local instance fieldGLGroup (d : ℕ) : IsTopologicalGroup (GeneralLinear d F.Carrier) :=
  (T).generalLinearTopologicalGroup d

open QuotientIntegration
open private isGeneric_smoothDual sign_smul_product from Langlands.Representation.Shahidi.CoefficientGammaProducts

section Quotients
variable {r n : ℕ} {V W V' W' : Type uV}
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup V'] [Module ℂ V'] [AddCommGroup W'] [Module ℂ W']
  {π : Representation ℂ (GeneralLinear (r + 1) F.Carrier) V}
  {σ : Representation ℂ (GeneralLinear (n + 1) F.Carrier) W}
  {π' : Representation ℂ (GeneralLinear (r + 1) F.Carrier) V'}
  {σ' : Representation ℂ (GeneralLinear (n + 1) F.Carrier) W'}
  (ψ : UnitaryAdditiveCharacter F.Carrier)
  (f : π.IntertwiningMap π') (hf : Function.Surjective f)
  (g : σ.IntertwiningMap σ') (hg : Function.Surjective g)
  {G H : RatFunc ℂ}
include hf hg

private theorem pairGamma_eq_of_quotients (ν : AdditiveHaarMeasure F.Carrier)
    (h : IsPadicPairGammaFactor F ψ ν π σ G) (h' : IsPadicPairGammaFactor F ψ ν π' σ' H) : G = H := by
  let := (T).valuativeRel
  let := (T).localField
  let : BorelSpace F.Carrier := ⟨rfl⟩
  let := borel (GeneralLinear (n + 1) F.Carrier)
  let : BorelSpace (GeneralLinear (n + 1) F.Carrier) := ⟨rfl⟩
  let := borel (upperUnipotent (n + 1) F.Carrier)
  let : BorelSpace (upperUnipotent (n + 1) F.Carrier) := ⟨rfl⟩
  let := borel (LeftUnipotentQuotient n F.Carrier)
  have hex : (∃ ℓ : glFunctionals ψ r π', ℓ.val ≠ 0) ∧
      (∃ k : glInverseFunctionals ψ n σ', k.val ≠ 0) := by
    rcases lt_trichotomy n r with hnr | he | hrn
    · have hq := (isPairGammaFactor_of_lt hnr).mp h'
      exact ⟨hq.2.1, hq.2.2.1⟩
    · subst r
      have hq := isPairGammaFactor_self.mp h'
      exact ⟨hq.2.1, hq.2.2.1⟩
    · exact absurd h' (not_isPairGammaFactor_of_lt hrn)
  obtain ⟨⟨ℓ, hℓ⟩, ⟨k, hk⟩⟩ := hex
  exact IsPairGammaFactor.eq_of_model_le (T).residueCardinality_gt_one
    (functionalsComap_ne_zero f hf ℓ hℓ) (functionalsComap_ne_zero g hg k hk) hℓ hk
    (coefficientModel_functionalsComap f hf ℓ).le (coefficientModel_functionalsComap g hg k).le h h'

/-- The gamma factor passes through surjective maps to generic representations. -/
theorem symmetricGamma_of_generic_quotients (ν : LocalFactor.PadicAbelian.SelfDualHaar T ψ)
    (hπ : IsGeneric ψ r π') (hσ : IsGeneric ψ n σ')
    (h : IsPadicSymmetricGammaFactor F ψ ν.val π σ G) : IsPadicSymmetricGammaFactor F ψ ν.val π' σ' G := by
  have h' := genericSymmetricGammaFactor_isPadic F ψ ν.val ν.property π' σ' hπ hσ
  unfold IsPadicSymmetricGammaFactor at h h' ⊢
  split_ifs at h h' ⊢
  · rwa [pairGamma_eq_of_quotients F ψ f hf g hg ν.val h h']
  · rwa [pairGamma_eq_of_quotients F ψ g hg f hf ν.val h h']

end Quotients

set_option hygiene false in
local notation "Rep[" i "]" => SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (i + 1) F.Carrier)

variable {a b c : ℕ} (A : Rep[a]) (B : Rep[b]) (C : Rep[c]) (S : Rep[b+1+c])
  (ψ : UnitaryAdditiveCharacter F.Carrier) (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)

/-- Signed comparison with self-dual rectangular measures for a fixed pair,
for every central character of the second factor. -/
def SelfDualLeviPairComparison {n : ℕ} (X : Rep[n]) : Prop :=
  ∀ ω : F.Carrierˣ →* ℂˣ, Classification.HasGLCentralCharacter F.Carrier (n + 1) X.representation ω →
    IsRectangularLeviGammaComparison F ψ ν ν.val A.representation X.representation ω

private theorem product_character (hS : IsGeneric ψ (b+1+c) S.representation)
    (he : EmbedsInTwoBlockProduct F B C S) (ωB ωC ω : F.Carrierˣ →* ℂˣ)
    (hB : Classification.HasGLCentralCharacter F.Carrier (b+1) B.representation ωB)
    (hC : Classification.HasGLCentralCharacter F.Carrier (c+1) C.representation ωC)
    (hω : Classification.HasGLCentralCharacter F.Carrier (b+1+c+1) S.representation ω) :
    ω = ωB * ωC := by
  obtain ⟨i, hi⟩ := he
  have hBC := hasGLCentralCharacter_twoBlockProduct.{uF,uV} F B C hB hC
  obtain ⟨ℓ,hℓ⟩ := hS.2.2
  have hex : ∃ v : S, v ≠ 0 := by
    by_contra! h
    apply hℓ
    exact LinearMap.ext fun v => by rw [h v]; simp
  obtain ⟨v,hv⟩ := hex
  ext z
  apply smul_left_injective ℂ hv
  apply hi
  dsimp only
  rw [← hω z, i.isIntertwining, hBC, map_smul]

set_option maxHeartbeats 2600000 in
/-- The signed comparison passes from two inducing factors to any generic
subrepresentation of their normalized product in the second slot. -/
theorem selfDualLeviPairComparison_of_embedding (hψ : (T).additiveConductor ψ = 0)
    (hA : IsGeneric ψ a A.representation) (hB : IsGeneric ψ b B.representation)
    (hC : IsGeneric ψ c C.representation) (hS : IsGeneric ψ (b+1+c) S.representation)
    (he : EmbedsInTwoBlockProduct F B C S)
    (hAB : SelfDualLeviPairComparison F A ψ ν B) (hAC : SelfDualLeviPairComparison F A ψ ν C) :
    SelfDualLeviPairComparison F A ψ ν S := by
  intro ω hω
  obtain ⟨ωB, hωB⟩ := UniformRankOneTwist.exists_hasGLCentralCharacter F B.representation hB.2.1 hB.1
  obtain ⟨ωC, hωC⟩ := UniformRankOneTwist.exists_hasGLCentralCharacter F C.representation hC.2.1 hC.1
  have hw := product_character.{uF,uV} F B C S ψ hS he ωB ωC ω hωB hωC hω
  obtain ⟨CB, GB, hCB, hGB, eqB⟩ := hAB ωB hωB
  obtain ⟨CC, GC, hCC, hGC, eqC⟩ := hAC ωC hωC
  obtain ⟨CS, hCS⟩ := PadicField.TopologicalData.leviShahidiLocalCoefficientExistence.{uF,max uF uV}
    T a (b+1+c) ψ hψ ν.val ν.val ν.val A S A.representation S.representation hA hS
  have hm := firstPastPairCoefficient_multiplication_embedded.{uF,uV} F A B C S he ψ ν ν.val hψ
    hA hB hC hS hCB hCC hCS
  obtain ⟨GB', GC', hGB', hGC', hp⟩ := exists_gammaFactor_twoBlock_smoothDual.{uF,uV} F A B C ψ ν hA hB hC
  rw [hGB'.unique hGB, hGC'.unique hGC] at hp
  obtain ⟨i,hi⟩ := he
  have hs := contragredientMap_surjective_of_injective_of_compact_cofinal
    (GeneralLinear.compactOpen_cofinal F T (b+1+c+1)) S.isSmooth
    (twoBlockProductSmoothRep F B C).isSmooth i hi
  refine ⟨CS, GB * GC, hCS, ?_, ?_⟩
  · exact symmetricGamma_of_generic_quotients F ψ (Representation.Equiv.refl A.representation).toIntertwiningMap
      (fun x => ⟨x, rfl⟩) (contragredientMap i) hs ν hA (isGeneric_smoothDual F ψ S.representation hS) hp
  · rw [hw, sign_smul_product, hm, eqB, eqC]

end Langlands.Shahidi
