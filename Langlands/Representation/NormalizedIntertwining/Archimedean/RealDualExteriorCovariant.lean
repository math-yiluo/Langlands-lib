import Langlands.Representation.NormalizedIntertwining.Archimedean.RealDualExteriorSegment
import Langlands.Representation.NormalizedIntertwining.Archimedean.RealSingletonProjectedTranslation
import Langlands.Representation.NormalizedIntertwining.Archimedean.RealSegmentQuotientProjection

/-! # Central characters of covariant maps for the paired rank-two flag -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
noncomputable section
namespace Langlands.NormalizedIntertwining.Archimedean.SingleTranslation.Singleton
open Langlands.Archimedean Langlands.Archimedean.HarishChandraPair
open Langlands.RealReductive Langlands.Archimedean.Kostant Langlands.Algebra
open Langlands.Automorphic Langlands.Automorphic.ComplexPlaceParameter
open Langlands.LocalFactor.Archimedean UniversalEnvelopingAlgebra VoganThetaParabolic
open LieEnvelopingEquiv (enveloping center)
open private changeCoordinates from Langlands.Representation.NormalizedIntertwining.Archimedean.RealPairedCharacterCoordinates
open private grade0 grade1 evaluate from Langlands.Representation.NormalizedIntertwining.Archimedean.RealPositiveSingletonHead
attribute [local instance 100] LieRing.ofAssociativeRing

local notation "σ" => mergedComplexLeviPairing 1
local notation "hσ" => mergedComplexLeviPairing_involutive 1
local notation "e" => mergedComplexLeviGrade 1
local notation "E" => glRealPairedLieMatrix σ hσ
local notation "U" => UniversalEnvelopingAlgebra ℂ (RealReductiveGroup.complexLieAlgebra (glReal 2))
local notation "B" => shape (Nat.succ_pos 0)

private theorem paired_center (z : (glReal 2).envelopingCenter) :
    center (enveloping (E)) z = realOrdinaryMatrixCenter 2 z := by
  let a := (enveloping (unitMatrixLieEquiv 2)).toAlgHom.comp
    (enveloping (glRealPairedLieProduct σ hσ)).toAlgHom
  have ha : (enveloping (E)).toAlgHom = a := by
    apply UniversalEnvelopingAlgebra.hom_ext
    ext X
    simp only [a, LieHom.comp_apply, AlgHom.coe_toLieHom, AlgHom.comp_apply,
      AlgEquiv.coe_toAlgHom, LieEnvelopingEquiv.enveloping_generator]
    rfl
  rw [← changeCoordinates σ hσ z]
  apply Subtype.ext
  exact DFunLike.congr_fun ha z.val

/-- Normalized parameter of the positive rank-two flag. -/
abbrev discretePair (d : ComplexCharacterData) : Fin 2 → ℂ :=
  ![d.exponent + (d.weight : ℂ)/2, d.exponent - (d.weight : ℂ)/2]

variable (d : ComplexCharacterData) (Q : VoganThetaParabolic (glReal 2))
  (hQ : ∀ Y, Y ∈ Q.lie ↔ (E Y).BlockTriangular (OrderDual.toDual ∘ e))
local notation "tr" => realFlagTrace B (positiveDiagonal 0 0 d) σ hσ

include hQ in
/-- Evaluation of a vector-valued covariant on the center. -/
theorem paired_covariant {V : Type} [AddCommGroup V] [Module ℂ V] (f : U →ₗ[ℂ] V)
    (hf : ∀ (Y : Q.lie) u, f (ι ℂ Y.val * u) = tr Y.val • f u)
    (z : (glReal 2).envelopingCenter) :
    f z.val = dualExteriorCharacter (discretePair d) z • f 1 := by
  let A := (Algebra.lmul ℂ (U)).comp (enveloping (E)).symm.toAlgHom
  have hunit (i j : Fin 2) (hij : i ≤ j) (u : U) :
      f (A (VermaGL.unitU 2 i j) u) = tr ((E).symm (Matrix.single i j 1)) • f u := by
    let Y := (E).symm (Matrix.single i j 1)
    have hY : Y ∈ Q.lie := by
      rw [hQ,show E Y = _ from (E).apply_symm_apply _]
      intro a b hab
      change e a < e b at hab
      fin_cases a <;> fin_cases b <;> simp [grade0,grade1] at hab ⊢
      fin_cases i <;> fin_cases j <;> simp at hij ⊢
    have he : (enveloping (E)).symm (ι ℂ (Matrix.single i j 1)) = ι ℂ Y := by
      apply (enveloping (E)).injective
      rw [AlgEquiv.apply_symm_apply,LieEnvelopingEquiv.enveloping_generator]
      exact congrArg (ι ℂ) ((E).apply_symm_apply _).symm
    change f ((enveloping (E)).symm (ι ℂ (Matrix.single i j 1)) * u) = _
    rw [he]
    exact hf ⟨Y,hY⟩ u
  have hz : A (realOrdinaryMatrixCenter 2 z).val 1 = z.val := by
    rw [← paired_center z]
    change (enveloping (E)).symm (enveloping (E) z.val) * 1 = _
    rw [AlgEquiv.symm_apply_apply,mul_one]
  apply (Module.Free.chooseBasis ℂ V).eval_injective
  ext p
  have hu (i j : Fin 2) (h : i < j) (u : U) : (p.comp f) (A (VermaGL.unitU 2 i j) u) = 0 := by
    rw [LinearMap.comp_apply,hunit i j h.le,evaluate,LieEquiv.apply_symm_apply]
    fin_cases i <;> fin_cases j <;> simp at h ⊢
  have hd (i : Fin 2) (u : U) : (p.comp f) (A (VermaGL.unitU 2 i i) u) =
      (discretePair d i + rho 2 i) * (p.comp f) u := by
    rw [LinearMap.comp_apply,hunit i i le_rfl,evaluate,LieEquiv.apply_symm_apply,map_smul]
    fin_cases i <;> simp [discretePair,rho,-mul_eq_mul_right_iff] <;> ring
  have h := VermaShifted.character_apply_functional 2 (fun i => discretePair d i + rho 2 i)
    A (p.comp f) hu hd (realOrdinaryMatrixCenter 2 z) 1
  rw [hz,← realPairedCharacterCoordinates (Equiv.refl _) (fun _ => rfl) (discretePair d) z] at h
  change p (f z.val) = p (dualExteriorCharacter (discretePair d) z • f 1)
  rw [map_smul]
  exact h

/-- The right adjoint value of a coefficient with the positive flag action
has the normalized character of its discrete pair. -/
def RealDualExteriorCovariant : Prop :=
  ∀ (d : ComplexCharacterData) (Q : VoganThetaParabolic (glReal 2)),
    (∀ Y, Y ∈ Q.lie ↔ (E Y).BlockTriangular (OrderDual.toDual ∘ e)) →
    ∀ (W : ModuleRep.{0,0,0} Q.parabolicPair) (C : ModuleRep.{0,0,0} Q.intermediatePair)
      (ε : C.Space →ₗ[ℂ] W.Space),
    (∀ Y x, W.lieAction Y x = realFlagTrace B (positiveDiagonal 0 0 d) σ hσ Y.val • x) →
    ModuleRep.IsRightAdjointValue Q.coinductionMap W C ε →
    HasSpecifiedInfinitesimalCharacter (glReal 2) C.lieAction (dualExteriorCharacter (discretePair d))

#check RealDualExteriorCovariant

theorem realDualExteriorCovariant : RealDualExteriorCovariant := by
  intro a P hP W C ε ha hε z
  let D := lift ℂ C.lieAction
  let scalar := algebraMap ℂ (Module.End ℂ C.Space) (dualExteriorCharacter (discretePair a) z)
  have hComp : ε.comp (D z.val) = ε.comp scalar := by
    ext x
    let f : U →ₗ[ℂ] W.Space := ε.comp ((LinearMap.applyₗ x).comp D.toLinearMap)
    have hf (Y : P.lie) (u : U) : f (ι ℂ Y.val * u) =
        realFlagTrace B (positiveDiagonal 0 0 a) σ hσ Y.val • f u := by
      change ε (D (ι ℂ Y.val * u) x) = _
      rw [map_mul,Module.End.mul_apply,lift_ι_apply]
      exact (hε.2.2.1 Y (D u x)).trans (ha Y _)
    have h := paired_covariant a P hP f hf z
    change ε (D z.val x) = dualExteriorCharacter (discretePair a) z • ε (D 1 x) at h
    rw [map_one,Module.End.one_apply] at h
    change ε (D z.val x) = ε (scalar x)
    rw [h,Module.algebraMap_end_apply,map_smul]
  have hs : C.Intertwines C scalar :=
    ⟨fun _ _ => by simp [scalar], fun _ _ => by simp [scalar]⟩
  have hR := connectedRealPointsInnerType _ _ (glReal 2) (glRealConnectedRealPoints 2)
  have hD : C.Intertwines C (D z.val) :=
    center_intertwines_of_restricted_adjoint C hR P.levi.compactInclusion (fun _ _ => rfl) z
  obtain ⟨_, _, hUnique⟩ := hε.2.2.2 C (ε.comp scalar)
    (fun k x => by
      change ε (scalar (C.groupAction (P.coinductionMap.groupHom k) x)) = W.groupAction k (ε (scalar x))
      rw [hs.1]
      exact hε.2.1 k (scalar x))
    (fun Y x => by
      change ε (scalar (C.lieAction (P.coinductionMap.lieHom Y) x)) = W.lieAction Y (ε (scalar x))
      rw [hs.2]
      exact hε.2.2.1 Y (scalar x))
  exact (hUnique _ ⟨hD,hComp⟩).trans (hUnique _ ⟨hs,rfl⟩).symm

end Langlands.NormalizedIntertwining.Archimedean.SingleTranslation.Singleton
