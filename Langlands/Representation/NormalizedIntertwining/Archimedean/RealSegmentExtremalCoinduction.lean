import Langlands.Representation.NormalizedIntertwining.Archimedean.RealSegmentExtremalLowering

/-! # Infinitesimal character of the coinduced extremal line -/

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
local notation "π" => translationScalarTwist (ModuleRep.lieAction F) (α.comp Q.projection)
local notation "d" => realSegmentTranslationParabolicDiagonal e σ hσ Q hQ
local notation "v₀" => (fun _ : Fin m => (S, T))
local notation "χ" => realPairedNormalizedCharacter σ hσ (realSegmentTranslationParameter B c v₀)

variable (W : ModuleRep.{0,0,0} Q.parabolicPair) (C : ModuleRep.{0,0,0} Q.intermediatePair)
  (ε : C.Space →ₗ[ℂ] W.Space) (i : W.Space →ₗ[ℂ] (TranslationTensorIndex n p m → ℂ))

/-- The coinduction of a parabolic module embedded in the twisted
extremal line has the normalized extremal character. -/
def RealSegmentExtremalCoinductionStatement : Prop :=
  (∀ a, e (σ a) = -e a) →
  (∀ X : Q.lie, glRealPairedLieMatrix σ hσ (Q.levi.complexInclusion (Q.projection X)) =
    blockDiagonalPart ℂ e (glRealPairedLieMatrix σ hσ X.val)) →
  (∀ a b, e a = e b ↔ blockIndex B a = blockIndex B b) →
  (∀ a b, blockIndex B a < blockIndex B b → e b < e a) →
  (∀ a, α (Q.projection (d (Pi.single a 1))) = c (blockIndex B a)) →
  (∀ a ∈ S.val, ∀ b ∉ S.val, e b < e a) → (∀ a ∈ T.val, ∀ b ∉ T.val, e a < e b) →
  Function.Injective i → (∀ x, i x ∈ realSegmentExtremalSubspace (m := m) S T) →
  (∀ X x, i (W.lieAction X x) = π X (i x)) →
  ModuleRep.IsRightAdjointValue Q.coinductionMap W C ε →
  HasSpecifiedInfinitesimalCharacter (glReal n) C.lieAction χ

set_option maxHeartbeats 1800000 in
theorem realSegmentExtremalCoinduction :
    RealSegmentExtremalCoinductionStatement e σ hσ Q hQ B α c S T W C ε i := by
  intro he hProjection hGrade hUpper hα hS hT hi him hiLie hε
  obtain ⟨r, hr⟩ : ∃ r : ℤ, realSegmentTranslationHeight e v₀ = (r : ℝ) :=
    ⟨_, realSegmentTranslationHeight_intCast e v₀⟩
  let J := {v : TranslationTensorIndex n p m // realSegmentTranslationHeight e v = (r : ℝ)}
  have heq (v : J) : v.val = v₀ := by
    by_contra hv
    exact (height_maximum_strict e S T hS hT v.val hv).ne (v.property.trans hr.symm)
  letI : Unique J := ⟨⟨⟨v₀, hr⟩⟩, fun v => Subtype.ext (heq v)⟩
  let L := realSegmentTranslationLayerModule (p := p) (m := m) e σ hσ he Q hQ hProjection r
  let E : L.Space ≃ₗ[ℂ] (J → ℂ) := realSegmentTranslationLayerCoordinates e r
  have hdim : Module.finrank ℂ L.Space = 1 := by
    rw [E.finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_unique]
  letI : Nontrivial L.Space := Module.nontrivial_of_finrank_pos (by rw [hdim]; exact Nat.one_pos : 0 < Module.finrank ℂ L.Space)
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
  have hmem (x) : i x ∈ H (r : ℝ) := by
    rw [← hr, realSegmentTranslationHighestLayer e S T hS hT]
    exact him x
  let j := i.codRestrict (H (r : ℝ)) hmem
  let q := (realSegmentTranslationNextHeight (p := p) (m := m) e r).mkQ
  let g : W.Space →ₗ[ℂ] L.Space := q.comp j
  have hinj : Function.Injective g := by
    apply (injective_iff_map_eq_zero g).mpr
    intro x hx
    apply hi
    rw [map_zero]
    have hym : i x ∈ H ((r : ℝ) + 1) := (Submodule.Quotient.mk_eq_zero
      (realSegmentTranslationNextHeight (p := p) (m := m) e r)).mp hx
    ext v
    apply hym
    by_cases h : v = v₀
    · rw [h, hr]; linarith
    · linarith [height_maximum_strict e S T hS hT v h]
  have hg (X : Q.lie) (x) : g (W.lieAction X x) = τ (Q.projection X) (g x) := by
    let y : H (r : ℝ) := ⟨_, (realSegmentTranslationFiltration (p := p) (m := m) σ hσ e he Q hQ
      hProjection (r : ℝ)).1.2 X (i x) (hmem x)⟩
    have hj : j (W.lieAction X x) = y + α (Q.projection X) • j x := Subtype.ext (hiLie X x)
    have hδ : Q.projection (X - Q.leviToLie (Q.projection X)) = 0 := by
      rw [map_sub, show Q.projection (Q.leviToLie (Q.projection X)) = Q.projection X from
        Q.projectionOnLevi _, sub_self]
    have hz := (realSegmentTranslationLayer (p := p) (m := m) e σ hσ he Q hQ hProjection r).1 _ hδ (g x)
    rw [map_sub, LinearMap.sub_apply, sub_eq_zero] at hz
    change q (j _) = _
    rw [hj, map_add, map_smul]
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

#check RealSegmentExtremalCoinductionStatement

end Langlands.NormalizedIntertwining.Archimedean
