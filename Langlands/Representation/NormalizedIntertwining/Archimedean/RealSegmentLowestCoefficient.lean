import Langlands.Representation.NormalizedIntertwining.Archimedean.RealSegmentQuotientLowering
/-! # The minimum-height quotient and its coinduced character -/
set_option autoImplicit false

open Langlands.Archimedean Langlands.Archimedean.HarishChandraPair
open Langlands.RealReductive Langlands.GroupScheme.GeneralLinear Langlands.Automorphic
open Langlands.GeneralLinear Langlands.Geometric Langlands.Automorphic.ComplexPlaceParameter

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open VoganThetaParabolic
open private height_maximum_strict from Langlands.Representation.NormalizedIntertwining.Archimedean.RealSegmentTranslationHighestLayer
open private layerFactorProjectedCharacter from Langlands.Representation.NormalizedIntertwining.Archimedean.RealSegmentTranslationLayerLowering

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n p m : ℕ} (e : Fin n → ℤ) (σ : Equiv.Perm (Fin n)) (hσ : Function.Involutive σ)
  (Q : VoganThetaParabolic (glReal n))
  (hQ : ∀ X, X ∈ Q.lie ↔ (glRealPairedLieMatrix σ hσ X).BlockTriangular (OrderDual.toDual ∘ e))
  (B : BlockShape n) (α : Q.levi.group.complexLieAlgebra →ₗ⁅ℂ⁆ ℂ) (c : Fin B.length → ℂ)
  (S T : TranslationSubset n p)

local notation "F" => Q.restrictCoefficient (realTranslationTensorPair n p m σ hσ)
local notation "H" => realSegmentTranslationHeightAtLeast (p := p) (m := m) e
local notation "d" => realSegmentTranslationParabolicDiagonal e σ hσ Q hQ
local notation "v₀" => (fun _ : Fin m => (S, T))
local notation "χ" => realPairedNormalizedCharacter σ hσ (realSegmentTranslationParameter B c v₀)

variable (he : ∀ a, e (σ a) = -e a)
  (hProjection : ∀ X : Q.lie, glRealPairedLieMatrix σ hσ (Q.levi.complexInclusion (Q.projection X)) =
    blockDiagonalPart ℂ e (glRealPairedLieMatrix σ hσ X.val))
  (hS : ∀ i ∈ S.val, ∀ j ∉ S.val, e i < e j)
  (hT : ∀ i ∈ T.val, ∀ j ∉ T.val, e j < e i)

/-- Integral height of the constant index. -/
def realSegmentConstantHeight (m : ℕ) : ℤ :=
  ∑ _ : Fin m, ((∑ i ∈ S.val, e i) - ∑ i ∈ T.val, e i)

local notation "r" => realSegmentConstantHeight e S T m

/-- Layer of the constant index. The strict separation assumptions in
`realSegmentLowestCoefficient` make this the bottom quotient. -/
abbrev realSegmentBottomLayer :=
  realSegmentTranslationLayerModule (p := p) (m := m) e σ hσ he Q hQ hProjection r

local notation "Y" => realSegmentBottomLayer (m := m) e σ hσ Q hQ S T he hProjection

include hS hT in
private theorem height_minimum_strict (v : TranslationTensorIndex n p m) (hv : v ≠ v₀) :
    realSegmentTranslationHeight e v₀ < realSegmentTranslationHeight e v := by
  have hneg (w : TranslationTensorIndex n p m) :
      realSegmentTranslationHeight (-e) w = -realSegmentTranslationHeight e w := by
    rw [realSegmentTranslationHeight_sum, realSegmentTranslationHeight_sum, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    simp only [Pi.neg_apply, Int.cast_neg, Finset.sum_neg_distrib, neg_sub_neg, neg_sub]
  have h := height_maximum_strict (-e) S T (fun i hi j hj => neg_lt_neg (hS i hi j hj))
    (fun i hi j hj => neg_lt_neg (hT i hi j hj)) v hv
  rwa [hneg,hneg,neg_lt_neg_iff] at h

/-- With strict grade separation, the minimum layer is a line quotient by
the kernel of the coordinate indexed by the prescribed subsets. -/
def RealSegmentLowestCoefficientStatement : Prop :=
  (∀ i ∈ S.val, ∀ j ∉ S.val, e i < e j) → (∀ i ∈ T.val, ∀ j ∉ T.val, e j < e i) →
  Module.finrank ℂ (Y).Space = 1 ∧
  ∃ f : (F).Space →ₗ[ℂ] (Y).Space, (F).Intertwines Y f ∧ Function.Surjective f ∧
    LinearMap.ker f = LinearMap.ker (LinearMap.proj v₀)

set_option maxHeartbeats 1600000 in
theorem realSegmentLowestCoefficient :
    RealSegmentLowestCoefficientStatement (m := m) e σ hσ Q hQ S T he hProjection := by
  intro hS hT
  have hr : realSegmentTranslationHeight e v₀ = (r : ℝ) := realSegmentTranslationHeight_intCast e v₀
  constructor
  · let J := {v : TranslationTensorIndex n p m // realSegmentTranslationHeight e v = (r : ℝ)}
    have heq (v : J) : v.val = v₀ := by
      by_contra hv
      exact (height_minimum_strict e S T hS hT v.val hv).ne (hr.trans v.property.symm)
    let : Unique J := ⟨⟨⟨v₀, hr⟩⟩, fun v => Subtype.ext (heq v)⟩
    let E : (Y).Space ≃ₗ[ℂ] (J → ℂ) := realSegmentTranslationLayerCoordinates e r
    rw [E.finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_unique]
  have hmem (x : (F).Space) : x ∈ H (r : ℝ) := by
    intro v hv
    rw [← hr] at hv
    by_cases h : v = v₀
    · exact False.elim (hv.ne (congrArg (realSegmentTranslationHeight e) h))
    exact False.elim (hv.not_ge (height_minimum_strict e S T hS hT v h).le)
  let j := (LinearMap.id (R := ℂ) (M := (F).Space)).codRestrict (H (r : ℝ)) hmem
  let N := realSegmentTranslationNextHeight (p := p) (m := m) e r
  refine ⟨N.mkQ.comp j,⟨fun _ _ => rfl,fun _ _ => rfl⟩,?_,?_⟩
  · intro y
    obtain ⟨x,rfl⟩ := N.mkQ_surjective y
    exact ⟨x.val,rfl⟩
  · rw [realSegmentLowestKernel e S T hS hT,hr]
    ext x
    exact Submodule.Quotient.mk_eq_zero N

variable (W : ModuleRep.{0,0,0} Q.parabolicPair) (C : ModuleRep.{0,0,0} Q.intermediatePair)
  (ε : C.Space →ₗ[ℂ] W.Space)

include hS hT in
set_option maxHeartbeats 1800000 in
theorem realSegmentLowestCoinduction
    (hGrade : ∀ a b, e a = e b ↔ blockIndex B a = blockIndex B b)
    (hUpper : ∀ a b, blockIndex B a < blockIndex B b → e b < e a)
    (hα : ∀ a, α (Q.projection (d (Pi.single a 1))) = c (blockIndex B a))
    (g : W.Space →ₗ[ℂ] (Y).Space) (hinj : Function.Injective g)
    (hLie : ∀ X x, g (W.lieAction X x) =
      translationScalarTwist (Y).lieAction (α.comp Q.projection) X (g x))
    (hε : ModuleRep.IsRightAdjointValue Q.coinductionMap W C ε) :
    HasSpecifiedInfinitesimalCharacter (glReal n) C.lieAction χ := by
  have hr : realSegmentTranslationHeight e v₀ = (r : ℝ) := realSegmentTranslationHeight_intCast e v₀
  let J := {v : TranslationTensorIndex n p m // realSegmentTranslationHeight e v = (r : ℝ)}
  have heq (v : J) : v.val = v₀ := by
    by_contra hv
    exact (height_minimum_strict e S T hS hT v.val hv).ne (hr.trans v.property.symm)
  let : Unique J := ⟨⟨⟨v₀, hr⟩⟩, fun v => Subtype.ext (heq v)⟩
  let L := realSegmentTranslationLayerModule (p := p) (m := m) e σ hσ he Q hQ hProjection r
  let E : L.Space ≃ₗ[ℂ] (J → ℂ) := realSegmentTranslationLayerCoordinates e r
  have hdim : Module.finrank ℂ L.Space = 1 := by
    rw [E.finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_unique]
  let : Nontrivial L.Space := Module.nontrivial_of_finrank_pos (by rw [hdim]; exact Nat.one_pos : 0 < Module.finrank ℂ L.Space)
  let τ := translationScalarTwist (L.lieAction.comp Q.leviToLie) α
  have hscalar : HasInfinitesimalCharacter τ := by
    intro z _
    obtain ⟨a, ha, _⟩ := LinearMap.existsUnique_eq_smul_id_of_finrank_eq_one hdim
      (UniversalEnvelopingAlgebra.lift ℂ τ z)
    exact ⟨a, ha⟩
  obtain ⟨ψ, hψ⟩ := exists_hasSpecifiedInfinitesimalCharacter Q.levi.group τ hscalar
  let P := blockRealCenterProjection σ hσ B e Q hQ hProjection hGrade
  have hchar : ψ.comp P = χ := by
    obtain ⟨v, _, h⟩ := layerFactorProjectedCharacter (p := p) (m := m) e σ hσ he Q hQ hProjection
      B r hGrade α c hUpper hα ⊤ L.Space τ (⊤ : Submodule ℂ L.Space).subtype ψ
      (fun y => ⟨⟨y, Submodule.mem_top⟩, rfl⟩) (fun _ _ => ⟨Submodule.mem_top, rfl⟩) hψ
    rw [heq v] at h
    exact h
  have hg (X : Q.lie) (x) : g (W.lieAction X x) = τ (Q.projection X) (g x) := by
    have hδ : Q.projection (X - Q.leviToLie (Q.projection X)) = 0 := by
      rw [map_sub, show Q.projection (Q.leviToLie (Q.projection X)) = Q.projection X from
        Q.projectionOnLevi _, sub_self]
    have hz := (realSegmentTranslationLayer (p := p) (m := m) e σ hσ he Q hQ hProjection r).1 _ hδ (g x)
    rw [map_sub, LinearMap.sub_apply, sub_eq_zero] at hz
    rw [hLie]
    exact congrArg (· + α (Q.projection X) • g x) hz
  have hW : HasSpecifiedInfinitesimalCharacter Q.levi.group (W.lieAction.comp Q.leviToLie) ψ := by
    apply HasSpecifiedInfinitesimalCharacter.of_injective Q.levi.group g _ hinj hψ
    intro X x
    exact (hg (Q.leviToLie X) x).trans (congrArg (fun a => τ a (g x)) (Q.projectionOnLevi X))
  have hnil (X) (hX : X ∈ Q.nilradical) : W.lieAction X = 0 := by
    change Q.projection X = 0 at hX
    ext x
    apply hinj
    rw [hg, hX, map_zero, LinearMap.zero_apply, LinearMap.zero_apply, map_zero]
  rw [← hchar]
  exact thetaParabolicCoinductionCharacter _ _ (glReal n)
    (connectedRealPointsInnerType _ _ (glReal n) (glRealConnectedRealPoints n)) Q P
    (fun z => (blockRealCenterProjection_eq σ hσ B e Q hQ hProjection hGrade hUpper z).1)
    W C ε hε hnil ψ hW

#check RealSegmentLowestCoefficientStatement
end Langlands.NormalizedIntertwining.Archimedean
