import Langlands.Endoscopy.Weighted.FacetOriginParameterTangents
import Langlands.GroupScheme.Lie.AffineBracketAdjoint
import Langlands.GroupScheme.Lie.ScalarExtensionCoordinates
import Langlands.GroupScheme.MatrixRepresentation.CharacterDifferential
import Langlands.GroupScheme.Rational.PointTopology

/-! # First-order evaluation of regular functions on a generic fibre -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct Matrix

namespace Langlands.Endoscopy.Weighted.Facet.OriginFibre

open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open scoped Langlands.GroupScheme.Lie.FieldLie

universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 50000

variable {R K : Type u} [CommRing R] [IsDomain R] [Field K] [Algebra R K]
    [IsFractionRing R K] {G : GroupScheme (Spec (CommRingCat.of K))}
    (M : IntegralModel R K G)

local notation "D" => Lie.coordinateAlgebra M.group
local notation "T" => K ⊗[R] D
local notation "sec" => AffineWeil.sectionsCoeffEquiv R M.group
local notation "gen" => AffineWeil.sectionsCoeffEquiv K G
local notation "extCoeff" => GeneralLinear.DualNumber.coefficientAlgMap
  (R := CommRingCat.of R) (Algebra.ofId R K)

def evalSection (s : M.integralSections) : T →ₐ[K] K :=
  AlgHom.liftEquiv R K D K ((Algebra.ofId R K).comp (sectionCoordinates M s))

def evalTangent (s : M.integralSections) (W : M.LieModule) : T →ₐ[K] DualNumber K :=
  AlgHom.liftEquiv R K D (DualNumber K) ((extCoeff).comp
    (Lie.pointCoordinates M.group (W.toMul.val * Lie.constant M.group (sec s))))

variable (s : M.integralSections) (W : M.LieModule)

/-- A function evaluated on integral sections and a specified derivative at
one section are represented by the same element on the generic fibre. -/
def HasJet (f : rationalPoints G → K) (v : K) : Prop :=
  ∃ z : T, (∀ y, evalSection M y z = f (M.integralPointMap y)) ∧
    (evalTangent M s W z).snd = v

section Linear

variable {n : Type} [Fintype n]

theorem jet_linear (f : rationalPoints G → n → K) (v : n → K)
    (h : ∀ i, HasJet M s W (fun p => f p i) (v i)) (l : (n → K) →ₗ[K] K) :
    HasJet M s W (fun p => l (f p)) (l v) := by
  classical
  have hl (x : n → K) : l x = ∑ i, x i * l (Pi.single i 1) := by
    have hx : ∑ i, x i • (Pi.single i 1 : n → K) = x := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    conv => lhs; rw [← hx, map_sum]
    simp only [map_smul, smul_eq_mul]
  unfold HasJet at h
  choose z hz hz' using h
  refine ⟨∑ i, l (Pi.single i 1) • z i, fun y => ?_, ?_⟩
  · change _ = l (f (M.integralPointMap y))
    rw [hl, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, hz, smul_eq_mul, mul_comm]
  · rw [hl, map_sum, TrivSqZeroExt.snd_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, TrivSqZeroExt.snd_smul, hz',
      smul_eq_mul, mul_comm]

end Linear

section Matrix

variable {n : Type} [Fintype n] [DecidableEq n] (ρ : MatrixRepresentation G n)

local notation "alg" A => CommAlgCat.of (CommRingCat.of K) A

private theorem action_map {A L : Type u} [CommRing A] [Algebra K A]
    [CommRing L] [Algebra K L] (f : A →ₐ[K] L) (g : Lie.AffinePoints G A) (v : n → K) (i : n) :
    f (ρ.affineAction (alg A) g (fun j => algebraMap K A (v j)) i) =
    ρ.affineAction (alg L) (Lie.affineMap G f g) (fun j => algebraMap K L (v j)) i := by
  have h := congrFun (ρ.affineAction_naturality (CommAlgCat.ofHom f) g
    (fun j => algebraMap K A (v j))) i
  change ρ.affineAction (alg L) (Lie.affineMap G f g) (fun j => f (algebraMap K A (v j))) i =
    f (ρ.affineAction (alg A) g (fun j => algebraMap K A (v j)) i) at h
  simpa only [AlgHom.commutes] using h.symm

private theorem action_const (g : Lie.AffinePoints G K) (v : n → K) :
    ρ.affineAction (alg (DualNumber K)) (Lie.constant G g)
      (fun j => algebraMap K (DualNumber K) (v j)) =
      fun j => algebraMap K (DualNumber K) (ρ.affineAction (alg K) g v j) := by
  funext j
  have h := action_map ρ (TrivSqZeroExt.inlAlgHom (CommRingCat.of K) K K) g v j
  simp only [Algebra.algebraMap_self_apply] at h
  exact h.symm

variable [IsAffineHom G.X.hom]

theorem jet_matrix (v : n → K) (i : n) :
    HasJet M s W (fun p => ρ.affineAction (alg K) (gen p) v i)
      ((ρ.tangentMatrix K (M.lieMap W).toMul *ᵥ
        ρ.affineAction (alg K) (gen (M.integralPointMap s)) v) i) := by
  refine ⟨ρ.affineAction (alg T) (universalPoint M) (fun j => algebraMap K T (v j)) i,
    fun y => ?_, ?_⟩
  · rw [action_map, evalSection, eval_section]
    simp only [Algebra.algebraMap_self_apply]
  · rw [action_map, evalTangent, eval_tangent M s _ W rfl, map_mul, LinearEquiv.mul_apply,
      action_const]
    generalize ρ.affineAction (alg K) (gen (M.integralPointMap s)) v = w
    have ht (a b : n) : ρ.tangentMatrix K (M.lieMap W).toMul a b =
        ((ρ.affineMatrix (alg (DualNumber K)) (M.lieMap W).toMul.val :
          Matrix n n (DualNumber K)) a b).snd := rfl
    rw [MatrixRepresentation.affineAction_apply]
    simp [ht, Matrix.mulVec, dotProduct, TrivSqZeroExt.snd_sum, TrivSqZeroExt.snd_mul,
      TrivSqZeroExt.algebraMap_eq_inl]

end Matrix

section Character

variable (χ : rationalCharacters G)

private def charValue {A : Type u} [CommRing A] [Algebra K A] (p : Lie.AffinePoints G A) : A :=
  Gm.affineUnitsEquiv (CommRingCat.of K) (CommAlgCat.of K A) (p ≫ χ.toMul.hom.hom)

private theorem charValue_map {A L : Type u} [CommRing A] [Algebra K A]
    [CommRing L] [Algebra K L] (f : A →ₐ[K] L) (p : Lie.AffinePoints G A) :
    f (charValue χ p) = charValue χ (Lie.affineMap G f p) := by
  unfold charValue
  rw [← Lie.affineMap_comp_grpHom]
  exact congrArg Units.val (Gm.affineUnitsEquiv_naturality (CommRingCat.of K)
    (CommAlgCat.ofHom f) (p ≫ χ.toMul.hom.hom)).symm

private theorem charValue_section (p : rationalPoints G) :
    charValue χ (gen p) = (rationalCharacterEval χ p : K) := by
  have h : gen p = rationalPointEquiv K G.X p := by
    apply Over.OverMorphism.ext
    rw [AffineWeil.sectionsCoeffEquiv_left, rationalPointEquiv_left]
  rw [h, rationalCharacterEval_eq_affineUnitsEquiv]
  rfl

variable [IsAffineHom G.X.hom]

theorem jet_character : HasJet M s W (fun p => (rationalCharacterEval χ p : K))
    (MatrixRepresentation.characterTangentScalar χ (M.lieMap W).toMul *
      (rationalCharacterEval χ (M.integralPointMap s) : K)) := by
  refine ⟨charValue χ (universalPoint M), fun y => ?_, ?_⟩
  · rw [charValue_map, evalSection, eval_section, charValue_section]
  · rw [charValue_map, evalTangent, eval_tangent M s _ W rfl]
    have hmul (p q : Lie.AffinePoints G (DualNumber K)) :
        charValue χ (p * q) = charValue χ p * charValue χ q := by
      simp only [charValue, Lie.mul_comp_hom, map_mul, Units.val_mul]
    rw [hmul, Lie.constant, ← charValue_map, charValue_section]
    simp [TrivSqZeroExt.snd_mul, charValue, MatrixRepresentation.characterTangentScalar]

end Character

variable [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]

theorem jet_adjoint (Y : Additive (lieKernel G K)) (l : Additive (lieKernel G K) →ₗ[K] K) :
    HasJet M s W (fun p => l (adjoint G K (gen p) Y))
      (l ⁅(GenericLie.equiv R G) (M.lieMap W), adjoint G K (gen (M.integralPointMap s)) Y⁆) := by
  let c := Lie.finiteCoordinates G
  let e := c.equiv (CommAlgCat.of (CommRingCat.of K) K)
  let ρ := Lie.adjointRepresentation c
  have hm (p : rationalPoints G) : ρ.affineAction (CommAlgCat.of K K) (gen p) (e Y) =
      e (adjoint G K (gen p) Y) := Lie.adjointRepresentation_affineAction c _ _ _
  have hb (Z : Additive (lieKernel G K)) : ρ.tangentMatrix K (M.lieMap W).toMul *ᵥ e Z =
      e ⁅(GenericLie.equiv R G) (M.lieMap W), Z⁆ :=
    Lie.adjointDifferentialLieHom_apply_bracket c _ Z
  have h := jet_linear M s W _ _ (jet_matrix M s W ρ (e Y)) (l.comp e.symm.toLinearMap)
  simpa only [hm, hb, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply] using h

end Langlands.Endoscopy.Weighted.Facet.OriginFibre
