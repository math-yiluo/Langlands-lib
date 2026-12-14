import Langlands.Covering.KazhdanPatterson.KPRankTwoOrdinaryCharacter
import Langlands.Automorphic.GeneralLinearL2SphericalHeckeCharacterProof

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 8192

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.KazhdanPatterson

open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Global.RestrictionSplitCentre Langlands.Automorphic Langlands.TraceFormula
open Langlands.Analysis Langlands.Analysis.OperatorIdeals
open GroupSchemeFunctions DiscreteHeckeIsolation CompletionPadic
open Langlands.Unramified Langlands.Correspondence

private local instance (K : Type) [Field K] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of K)

private local instance (K : Type) [Field K] (n : ℕ) :
    Smooth (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of K)

namespace RankTwoMoments

variable {K : Type} [Field K] [NumberField K]

local notation "GLG" => GroupScheme.GeneralLinear.groupScheme (Fin (1 + 1)) (CommRingCat.of K)
local notation "hGL" => isConnectedReductive_generalLinear K (Fin (1 + 1))
local notation "H" => CanonicalL2 K 1
open Langlands.TraceFormula.RestrictedTensor

attribute [local instance]
  CuspidalSpectralPresentation.associatedSpectrumLocalTopology
  CuspidalSpectralPresentation.associatedSpectrumLocalTopologicalGroup
  CuspidalSpectralPresentation.associatedSpectrumLocalMeasurableSpace
  CuspidalSpectralPresentation.associatedSpectrumLocalBorelSpace

local instance {r : ℕ} (v : FinitePlace K) : SecondCountableTopology (FiniteLocalGL K (r + 1) v) :=
  (padicField v).canonicalTopologicalData.generalLinearSecondCountableTopology (r + 1)

local instance (v : FinitePlace K) : (sphericalHaar (padicField v) 1).IsHaarMeasure :=
  sphericalHaar_isHaar (padicField v) 1

local notation "π" => canonicalL2BoundedRightAction hGL
local notation "σ" => canonicalL2RightAction K GLG centralSplitTorusCharacter hGL

variable {V : Finset (FinitePlace K)}
local notation "W" => {v // v ∉ V}

/-- Sphericity of a subspace at every outside place. -/
def OutsideSpherical (V : Finset (FinitePlace K)) (P : Submodule ℂ H) : Prop :=
  ∀ w : {v // v ∉ V}, ∃ x ∈ P, x ≠ 0 ∧ x ∈ fixedVectors (canonicalL2LocalAction K 1 w.val)
    (sphericalSubgroup (padicField w.val) 1)

/-- The parameter family acts by Satake evaluation on all the outside fixed spaces. -/
def OutsideEigen (P : Submodule ℂ H) (z : W → Pair) : Prop :=
  ∀ w : W, HasSphericalHeckeCharacterOn (canonicalL2LocalAction K 1 w.val) P
    (eval (padicField w.val) (z w))


private theorem hecke_scalar {P : Submodule ℂ H} (w : W)
    (χ : SphericalHeckeAlgebra (padicField w.val) 1 →ₐ[ℂ] ℂ)
    (hχ : HasSphericalHeckeCharacterOn (canonicalL2LocalAction K 1 w.val) P χ)
    (f : SphericalHeckeAlgebra (padicField w.val) 1) (x : H) (hx : x ∈ P)
    (hf : ∀ g ∈ sphericalSubgroup (padicField w.val) 1, canonicalL2LocalAction K 1 w.val g x = x) :
    ordinaryHecke (K := K) V w f x = χ f • x := by
  let ρ := canonicalL2LocalAction K 1 w.val
  let y := Hecke.toSmoothFixed (sphericalOpenSubgroup (padicField w.val) 1) ρ x hf
  let J := (smoothVectors ρ).subtype
  have hJ : IsOccurrence π (kpLinearPlaceMap K 1 w.val) (smoothPart ρ) J := fun _ _ => rfl
  have he := heckeOperator_occurrence (Gv := FiniteLocalGL K (1 + 1) w.val) (sphericalHaar (padicField w.val) 1) π
    (kpLinearPlaceMap K 1 w.val) (norm_canonicalL2RightAction hGL)
    (continuous_ordinaryAction w.val) (isSmooth_smoothPart ρ) hJ
    (Hecke.HeckeAlgebra.toTestFunction (sphericalHaar (padicField w.val) 1) (Hecke.HeckeAlgebra.Corner.toHeckeAlgebra
      (sphericalHaar (padicField w.val) 1) (sphericalOpenSubgroup (padicField w.val) 1)
      (sphericalOpenSubgroup_isCompact (padicField w.val) 1) f)) y.val
  have hscalar := congrArg (fun t : fixedVectors (smoothPart ρ) (sphericalSubgroup (padicField w.val) 1) => J t.val) (hχ.2 f y hx)
  exact he.trans hscalar

/-- Uniform local bound independent of the discrete summand. -/
def ordinaryBound (V : Finset (FinitePlace K)) (w : {v // v ∉ V}) : ℝ :=
  ‖ordinaryHecke (K := K) V w (U (padicField w.val))‖

theorem exists_outsideEigen {P : Submodule ℂ H} (hi : IsIrreducibleSubrepresentation σ P)
    (hs : OutsideSpherical (K := K) V P) :
    ∃ z : W → Pair, OutsideEigen (K := K) P z ∧
      ∀ w, Hermitian (z w) ∧ ‖trace (z w)‖ ≤ ordinaryBound V w := by
  have h (w : W) : ∃ z : Pair,
      HasSphericalHeckeCharacterOn (canonicalL2LocalAction K 1 w.val) P (eval (padicField w.val) z) ∧
      Hermitian z ∧ ‖trace z‖ ≤ ordinaryBound V w := by
    obtain ⟨χ,hχ⟩ := generalLinearL2SphericalHeckeCharacter K 1 w.val P hi (hs w)
    let ρ := canonicalL2LocalAction K 1 w.val
    let b : InvariantPositiveForm (smoothPart ρ) :=
      { toInnerProductCore := InnerProductSpace.toCore
        invariant := fun g x y => inner_canonicalL2RightAction hGL (kpLinearPlaceMap K 1 w.val g)
          x.val y.val }
    obtain ⟨x,hx,hne⟩ := hχ.1
    obtain ⟨z, hz, rfl⟩ := character_pair_of_form (padicField w.val) (smoothPart ρ)
      (isSmooth_smoothPart ρ) b x hne χ (fun f => hχ.2 f x hx)
    refine ⟨z, hχ, hz, ?_⟩
    obtain ⟨y,hy,hny,hfy⟩ := hs w
    have hl := (ordinaryHecke (K := K) V w (U (padicField w.val))).le_opNorm y
    rw [hecke_scalar (K := K) (P := P) w _ hχ (U (padicField w.val)) y hy (fun g hg => hfy ⟨g, hg⟩), eval_U, norm_smul] at hl
    exact le_of_mul_le_mul_right hl (norm_pos_iff.mpr hny)
  choose z hz using h
  exact ⟨z, fun w => (hz w).1, fun w => (hz w).2⟩

private theorem hecke_comm (w : W) (f : SphericalHeckeAlgebra (padicField w.val) 1)
    (Q : H →L[ℂ] H) (hQ : ∀ a x, Q (σ a x) = σ a (Q x)) (x : H) :
    Q (ordinaryHecke (K := K) V w f x) = ordinaryHecke (K := K) V w f (Q x) := by
  let ν := sphericalHaar (padicField w.val) 1
  let inc := kpLinearPlaceMap K 1 w.val
  let t := Hecke.HeckeAlgebra.toTestFunction ν (Hecke.HeckeAlgebra.Corner.toHeckeAlgebra
    ν (sphericalOpenSubgroup (padicField w.val) 1)
      (sphericalOpenSubgroup_isCompact (padicField w.val) 1) f)
  have hi : Integrable (fun g => t g • π (inc g) x) ν :=
    isometricActionIntegrand_integrable ν ((π).comp inc)
      (fun g y => norm_canonicalL2RightAction hGL (inc g) y)
      (fun y => (continuous_ordinaryAction w.val y).aestronglyMeasurable) t (t.integrable ν) x
  change Q (∫ g, t g • π (inc g) x ∂ν) = ∫ g, t g • π (inc g) (Q x) ∂ν
  rw [← Q.integral_comp_comm hi]
  refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
  dsimp only
  rw [map_smul]
  exact congrArg (t g • ·) (hQ (inc g) x)

private theorem word_comm (l : List (W × ℕ × ℤ))
    (Q : H →L[ℂ] H) (hQ : ∀ a x, Q (σ a x) = σ a (Q x)) (x : H) :
    Q (ordinaryWordOperator (K := K) V l x) = ordinaryWordOperator (K := K) V l (Q x) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    let X := ordinaryHecke (K := K) V a.1
      (ordinaryTest (p := residuePrime a.1.val) (padicField a.1.val) a.2.1 a.2.2)
    change Q (X (ordinaryWordOperator (K := K) V l x)) = X (ordinaryWordOperator (K := K) V l (Q x))
    exact (hecke_comm (K := K) a.1 _ Q hQ _).trans (congrArg X ih)

local notation "Disc" => discreteSpectrum K GLG hGL
private theorem compress_mul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (Q : Submodule ℂ E) [CompleteSpace Q] (X B : E →L[ℂ] E)
    (hX : ∀ x, Q.starProjection (X x) = X (Q.starProjection x)) :
    Q.orthogonalProjectionOnto ∘L (X * B) ∘L Q.subtypeL =
      (Q.orthogonalProjectionOnto ∘L X ∘L Q.subtypeL).comp
        (Q.orthogonalProjectionOnto ∘L B ∘L Q.subtypeL) := by
  apply ContinuousLinearMap.ext
  intro x
  apply Subtype.ext
  change Q.starProjection (X (B x)) = Q.starProjection (X (Q.starProjection (B x)))
  rw [← hX, Submodule.starProjection_eq_self_iff.mpr (Q.starProjection_apply_mem _)]


private theorem comp_tc {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (Q : Submodule ℂ E) [CompleteSpace Q] (X B : E →L[ℂ] E)
    (hX : ∀ x, Q.starProjection (X x) = X (Q.starProjection x))
    (hB : IsTraceClass (Q.orthogonalProjectionOnto ∘L B ∘L Q.subtypeL)) :
    IsTraceClass (Q.orthogonalProjectionOnto ∘L (X * B) ∘L Q.subtypeL) := by
  rw [compress_mul Q X B hX]
  exact isTraceClass_postcomp _ _ hB

theorem tcDisc (B : H →L[ℂ] H) : IsTraceClass (ordinaryDiscrete (K := K) B) ↔
    IsTraceClass ((Disc).orthogonalProjectionOnto ∘L B ∘L (Disc).subtypeL) := by
  unfold ordinaryDiscrete
  norm_num only

theorem traceDisc (B : H →L[ℂ] H) : operatorTrace (ordinaryDiscrete (K := K) B) =
    operatorTrace ((Disc).orthogonalProjectionOnto ∘L B ∘L (Disc).subtypeL) := by
  unfold ordinaryDiscrete
  norm_num only

set_option maxHeartbeats 5500000 in
theorem discrete_word_traceClass (B : H →L[ℂ] H)
    (hB : IsTraceClass (ordinaryDiscrete (K := K) B)) (l : List (W × ℕ × ℤ)) :
    IsTraceClass (ordinaryDiscrete (K := K) (ordinaryWordOperator (K := K) V l * B)) := by
  let X := ordinaryWordOperator (K := K) V l
  have hw := word_comm (K := K) l (Disc).starProjection
    (starProjection_map_comm (E := ↥H) σ (norm_canonicalL2RightAction hGL)
      (discretePart_invariant (E := ↥H) σ (norm_canonicalL2RightAction hGL)))
  exact (tcDisc (K := K) (X * B)).mpr (comp_tc (E := ↥H) Disc X B hw ((tcDisc (K := K) B).mp hB))

/-- The fixed range condition on an ambient operator. -/
def OutsideFixed (V : Finset (FinitePlace K)) (B : H →L[ℂ] H) : Prop :=
  ∀ v ∉ V, ∀ x, ∀ g ∈ sphericalSubgroup (padicField v) 1,
    canonicalL2LocalAction K 1 v g (B x) = B x

private theorem project_fixed (P : Submodule ℂ H) [CompleteSpace P]
    (hi : IsIrreducibleSubrepresentation σ P) (B : H →L[ℂ] H)
    (hf : OutsideFixed (K := K) V B) (x : H) (w : W)
    (g : FiniteLocalGL K 2 w.val) (hg : g ∈ sphericalSubgroup (padicField w.val) 1) :
    canonicalL2LocalAction K 1 w.val g (P.starProjection (B x)) = P.starProjection (B x) := by
  have hp := starProjection_map_comm (E := ↥H) (Q := P) σ (norm_canonicalL2RightAction hGL) hi.2.2.1
    (kpLinearPlaceMap K 1 w.val g) (B x)
  exact hp.symm.trans (congrArg P.starProjection (hf w.val w.property x g hg))

/-- The coefficient of a closed summand. -/
def ordinaryCoeff (P : Submodule ℂ H) [CompleteSpace P] (B : H →L[ℂ] H) : ℂ :=
  operatorTrace (P.orthogonalProjectionOnto ∘L B ∘L P.subtypeL)

theorem coeff_word (P : Submodule ℂ H) [CompleteSpace P]
    (hi : IsIrreducibleSubrepresentation σ P) (B : H →L[ℂ] H)
    (hf : OutsideFixed (K := K) V B) (l : List (W × ℕ × ℤ)) (z : W → Pair)
    (hz : OutsideSpherical (K := K) V P → OutsideEigen (K := K) P z) :
    ordinaryCoeff (K := K) P (ordinaryWordOperator (K := K) V l * B) =
      word l z * ordinaryCoeff (K := K) P B := by
  unfold ordinaryCoeff
  rw [← operatorTrace_smul_any]
  apply congrArg operatorTrace
  apply ContinuousLinearMap.ext
  intro x
  apply Subtype.ext
  change P.starProjection (ordinaryWordOperator (K := K) V l (B x)) = word l z • P.starProjection (B x)
  rw [word_comm (K := K) l P.starProjection
    (starProjection_map_comm (E := ↥H) (Q := P) σ (norm_canonicalL2RightAction hGL) hi.2.2.1)]
  have hfix := project_fixed (K := K) P hi B hf x
  by_cases hn : P.starProjection (B x) = 0
  · rw [hn, map_zero, smul_zero]
  have hm := P.starProjection_apply_mem (B x)
  have he := hz (fun w => ⟨_, hm, hn, fun g => hfix w g g.2⟩)
  induction l with
  | nil => exact (one_smul ℂ _).symm
  | cons a l ih =>
    let f := ordinaryTest (p := residuePrime a.1.val) (padicField a.1.val) a.2.1 a.2.2
    change ordinaryHecke (K := K) V a.1 f (ordinaryWordOperator (K := K) V l (P.starProjection (B x))) =
      (trace (z a.1) ^ a.2.1 * det (z a.1) ^ a.2.2 * word l z) • P.starProjection (B x)
    rw [ih, map_smul, hecke_scalar (K := K) (P := P) a.1 _ (he a.1) f _ hm (hfix a.1),
      smul_smul, mul_comm (word l z)]
    exact congrArg (fun c : ℂ => (c * word l z) • P.starProjection (B x))
      (eval_ordinaryTest _ _ _ _)

theorem coeff_zero (P : Submodule ℂ H) [CompleteSpace P]
    (hi : IsIrreducibleSubrepresentation σ P) (B : H →L[ℂ] H)
    (hf : OutsideFixed (K := K) V B) (hn : ¬ OutsideSpherical (K := K) V P) :
    ordinaryCoeff (K := K) P B = 0 := by
  have he : P.orthogonalProjectionOnto ∘L B ∘L P.subtypeL = 0 := by
    apply ContinuousLinearMap.ext
    intro x
    apply Subtype.ext
    change P.starProjection (B x) = 0
    by_contra hx
    exact hn fun w => ⟨_, P.starProjection_apply_mem (B x), hx,
      fun g => project_fixed (K := K) P hi B hf x w g g.2⟩
  rw [ordinaryCoeff, he, operatorTrace_zero]

end RankTwoMoments
end Langlands.KazhdanPatterson
