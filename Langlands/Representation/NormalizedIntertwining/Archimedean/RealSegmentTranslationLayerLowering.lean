import Langlands.Representation.NormalizedIntertwining.Archimedean.RealSegmentTranslationLayerCharacter
import Langlands.Representation.RealReductive.Vogan.ThetaParabolicFiniteLayer

/-! # Central lowering for a shifted real translation layer -/

set_option autoImplicit false

open Langlands.Archimedean Langlands.Archimedean.HarishChandraPair
open Langlands.RealReductive Langlands.GroupScheme.GeneralLinear Langlands.Automorphic
open Langlands.GeneralLinear Langlands.Geometric Langlands.Archimedean.Kostant
open Langlands.Algebra Langlands.Automorphic.ComplexPlaceParameter UniversalEnvelopingAlgebra

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

attribute [local instance 100] LieRing.ofAssociativeRing

open VoganThetaParabolic
open private translationLeviUnit from Langlands.Representation.NormalizedIntertwining.Archimedean.RealSegmentTranslationLayerCharacter

/-- Add a one-dimensional infinitesimal action to a Lie action. -/
def translationScalarTwist {A V : Type*} [LieRing A] [LieAlgebra ℂ A] [AddCommGroup V] [Module ℂ V]
    (π : A →ₗ⁅ℂ⁆ Module.End ℂ V) (α : A →ₗ⁅ℂ⁆ ℂ) : A →ₗ⁅ℂ⁆ Module.End ℂ V where
  toFun X := π X + α X • (1 : Module.End ℂ V)
  map_add' X Y := by rw [map_add, map_add, add_smul]; abel
  map_smul' c X := by simp only [map_smul, smul_add, smul_smul, smul_eq_mul, RingHom.id_apply]
  map_lie' {X Y} := by
    simp only [LieHom.map_lie, LieRing.of_associative_ring_bracket, mul_comm (α X),
      sub_self, zero_smul, add_zero, add_mul, mul_add, mul_smul_comm, smul_mul_assoc,
      one_mul, mul_one, smul_add, smul_smul]
    abel

variable {n p m : ℕ} (e : Fin n → ℤ) (σ : Equiv.Perm (Fin n)) (hσ : Function.Involutive σ)
  (he : ∀ i, e (σ i) = -e i) (Q : VoganThetaParabolic (glReal n))
  (hQ : ∀ X, X ∈ Q.lie ↔ (glRealPairedLieMatrix σ hσ X).BlockTriangular (OrderDual.toDual ∘ e))
  (hProjection : ∀ X : Q.lie,
    glRealPairedLieMatrix σ hσ (Q.levi.complexInclusion (Q.projection X)) =
      blockDiagonalPart ℂ e (glRealPairedLieMatrix σ hσ X.val))
  (B : BlockShape n) (r : ℤ)
  (hGrade : ∀ i j, e i = e j ↔ blockIndex B i = blockIndex B j)

local notation "L" => realSegmentTranslationLayerModule (p := p) (m := m) e σ hσ he Q hQ hProjection r
local notation "d" => realSegmentTranslationParabolicDiagonal e σ hσ Q hQ
local notation "N" => blockRanks B Unit
local notation "D" => blockRealLeviLieEquiv B σ hσ e Q hQ hProjection hGrade
local notation "J" => {v : TranslationTensorIndex n p m // realSegmentTranslationHeight e v = (r : ℝ)}

local notation "F" => Q.restrictCoefficient (realTranslationTensorPair n p m σ hσ)
local notation "H" => realSegmentTranslationHeightAtLeast (p := p) (m := m) e
local notation "P" => blockRealCenterProjection σ hσ B e Q hQ hProjection hGrade

variable (α : Q.levi.group.complexLieAlgebra →ₗ⁅ℂ⁆ ℂ) (c : Fin B.length → ℂ)
  (χ : (glReal n).envelopingCenter →ₐ[ℂ] ℂ)

local notation "τ" => translationScalarTwist (LieHom.comp (ModuleRep.lieAction L) Q.leviToLie) α
local notation "π" => translationScalarTwist (ModuleRep.lieAction F) (α.comp Q.projection)

set_option maxHeartbeats 1600000 in
private theorem layerFactorProjectedCharacter
    (hUpper : ∀ i j, blockIndex B i < blockIndex B j → e j < e i)
    (hα : ∀ i, α (Q.projection (d (Pi.single i 1))) = c (blockIndex B i))
    (U : Submodule ℂ (L).Space) (Y : Type) [AddCommGroup Y] [Module ℂ Y]
    [FiniteDimensional ℂ Y] [Nontrivial Y]
    (ξ : Q.levi.group.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ Y) (f : U →ₗ[ℂ] Y)
    (ψ : Q.levi.group.envelopingCenter →ₐ[ℂ] ℂ) (hs : Function.Surjective f)
    (hf : ∀ X (x : U), ∃ h : τ X x.val ∈ U, f ⟨τ X x.val, h⟩ = ξ X (f x))
    (hψ : HasSpecifiedInfinitesimalCharacter Q.levi.group ξ ψ) :
    ∃ v : J, (∀ a, Monotone fun j => translationIndexWeight v.val (B.index a j)) ∧
      ψ.comp P = realPairedNormalizedCharacter σ hσ (realSegmentTranslationParameter B c v.val) := by
  let C := LieEnvelopingEquiv.center (LieEnvelopingEquiv.enveloping D)
  have hact : ∀ z : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (GLProd ℂ N)),
       lift ℂ (ξ.comp (D).toLieHom) z.val = (ψ.comp C.toAlgHom) z • 1 := by
    intro z
    rw [← lift_enveloping_apply]
    exact (hψ (C z)).trans (Algebra.algebraMap_eq_smul_one _)
  have hfac := realSegmentTranslationLayerFactors (p := p) (m := m) e σ hσ he Q hQ hProjection B r
    c (ξ.comp (D).toLieHom) (ψ.comp C.toAlgHom) U.subtype f Subtype.val_injective hs (by
      intro a x
      let X := D (glBasis ℂ N ⟨a.1, a.2, a.2⟩)
      obtain ⟨h, hx⟩ := hf X x
      have hd : Q.leviToLie X = d (Pi.single (B.index a.1.2 a.2) 1) :=
        translationLeviUnit e σ hσ Q hQ hProjection B hGrade a
      have ha : α X = c a.1.2 := by
        have h₁ := hα (B.index a.1.2 a.2)
        rw [← hd, blockIndex_index] at h₁
        exact (congrArg α (Q.projectionOnLevi X)).symm.trans h₁
      refine ⟨(⟨_, h⟩ : U) - c a.1.2 • x, ?_, ?_⟩
      · change (L).lieAction (Q.leviToLie X) x.val + α X • x.val - c a.1.2 • x.val = _
        rw [hd, ha, add_sub_cancel_right]
        rfl
      · rw [map_sub, map_smul, hx]
        rfl) hact
  obtain ⟨v, μ, hmono, hμ, hchar⟩ := hfac
  refine ⟨v, ?_, ?_⟩
  · intro a j k hjk
    have h := hmono ((), a) hjk
    simpa only [hμ, Complex.add_re, Complex.ofReal_re, add_le_add_iff_left] using h
  · have hlevi : ψ = blockRealLeviCharacter σ hσ B e Q hQ hProjection hGrade μ := by
      ext z
      have h := AlgHom.congr_fun hchar (C.symm z)
      exact (congrArg (fun t => ψ t) (C.apply_symm_apply z)).symm.trans h
    have hparam : blockRealInfinitesimalParameter B μ = realSegmentTranslationParameter B c v.val := by
      funext a
      unfold blockRealInfinitesimalParameter realSegmentTranslationParameter
      rw [hμ, show B.index (B.indexEquiv.symm a).1 (B.indexEquiv.symm a).2 = a from
        B.indexEquiv.apply_symm_apply a]
      rfl
    rw [hlevi, blockRealInfinitesimalParameter_eq σ hσ B e Q hQ hProjection hGrade hUpper μ, hparam]

/-- Exclusion of the weakly increasing weights of one layer gives a
central lowering from that height to the next one. -/
def RealSegmentTranslationLayerLoweringStatement : Prop :=
  (∀ i, e (σ i) = -e i) →
  (∀ X : Q.lie, glRealPairedLieMatrix σ hσ (Q.levi.complexInclusion (Q.projection X)) =
    blockDiagonalPart ℂ e (glRealPairedLieMatrix σ hσ X.val)) →
  (∀ i j, e i = e j ↔ blockIndex B i = blockIndex B j) →
  (∀ i j, blockIndex B i < blockIndex B j → e j < e i) →
  (∀ i, α (Q.projection (d (Pi.single i 1))) = c (blockIndex B i)) →
  (∀ v : J, (∀ a, Monotone fun j => translationIndexWeight v.val (B.index a j)) →
    χ ≠ realPairedNormalizedCharacter σ hσ (realSegmentTranslationParameter B c v.val)) →
  CoinductionCenterLowers.{0,0,0,0} Q π χ (H (r : ℝ)) (H ((r : ℝ) + 1))

set_option maxHeartbeats 1600000 in
theorem realSegmentTranslationLayerLowering :
    RealSegmentTranslationLayerLoweringStatement (p := p) (m := m) e σ hσ Q hQ B r α c χ := by
  intro he hProjection hGrade hUpper hα hsep
  let q := (realSegmentTranslationNextHeight (p := p) (m := m) e r).mkQ
  let proj := blockRealCenterProjection σ hσ B e Q hQ hProjection hGrade
  let layer := realSegmentTranslationLayerModule (p := p) (m := m) e σ hσ he Q hQ hProjection r
  let act := translationScalarTwist (layer.lieAction.comp Q.leviToLie) α
  apply thetaParabolicFiniteLayer Q proj π χ _ _ act q _ _ _
  · intro U Y _ _ _ _ ξ f ψ hs hf hψ
    obtain ⟨v, hmono, hchar⟩ := layerFactorProjectedCharacter e σ hσ he Q hQ hProjection B r hGrade
      α c hUpper hα U Y ξ f ψ hs hf hψ
    rw [hchar]
    exact hsep v hmono
  · exact fun z => (blockRealCenterProjection_eq σ hσ B e Q hQ hProjection hGrade hUpper z).1
  · intro X x
    have hx := (realSegmentTranslationFiltration (p := p) (m := m) σ hσ e he Q hQ hProjection
      (r : ℝ)).1.2 X x.val x.property
    let y : H (r : ℝ) := ⟨_, hx⟩
    let a := α (Q.projection X)
    have heq : π X x.val = (y + a • x).val := rfl
    have hδ : Q.projection (X - Q.leviToLie (Q.projection X)) = 0 := by
      rw [map_sub, show Q.projection (Q.leviToLie (Q.projection X)) = Q.projection X from
        Q.projectionOnLevi _, sub_self]
    have hzero := (realSegmentTranslationLayer (p := p) (m := m) e σ hσ he Q hQ hProjection r).1
      _ hδ (q x)
    rw [map_sub, LinearMap.sub_apply, sub_eq_zero] at hzero
    refine ⟨heq.symm ▸ (y + a • x).property, ?_⟩
    rw [show (⟨_, _⟩ : H (r : ℝ)) = y + a • x from Subtype.ext heq, map_add, map_smul]
    exact congrArg (· + a • q x) hzero
  · intro x hx
    change x ∈ realSegmentTranslationNextHeight (p := p) (m := m) e r
    exact (Submodule.Quotient.mk_eq_zero _).mp hx

#check RealSegmentTranslationLayerLoweringStatement

end Langlands.NormalizedIntertwining.Archimedean
