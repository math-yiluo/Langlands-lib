import Langlands.GroupScheme.Torus.MultiplicativeTypeGaloisPointsProof

/-! # Evaluation of geometric characters over a separable closure -/

noncomputable section
open CategoryTheory AlgebraicGeometry Multiplicative Langlands.GroupScheme
open scoped CategoryTheory.MonObj
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
namespace Langlands.Endoscopy.GeometricTransfer.RealPhase
open GaloisPointComparison

variable (k L : Type) [Field k] [Field L] [Algebra k L] [IsSepClosure k L]
  (G : GroupScheme (Spec (CommRingCat.of k)))
local notation "GL" => (baseChanged k L G)
local notation "X" => (rationalCharacters (baseChanged k L G))
local notation "P" => (G.affinePoints (CommAlgCat.of k L))

/-- The multiplicative form of evaluation on all geometric characters. -/
def evaluation : P →* (Multiplicative X →* Lˣ) :=
  MonoidHom.mk' (fun a => MonoidHom.mk'
    (fun x : Multiplicative X => rationalCharacterEval x.toAdd ((baseChangeCoeffEquiv k L G).symm a))
    (fun x y => rationalCharacterEval_add x.toAdd y.toAdd _)) (by
      intro a b
      apply MonoidHom.ext
      intro x
      exact (congrArg (rationalCharacterEval x.toAdd) (map_mul (baseChangeCoeffEquiv k L G).symm a b)).trans
        (map_mul _ _ _))

omit [IsSepClosure k L] in
theorem evaluation_apply (a : P) (x : X) :
    evaluation k L G a (ofAdd x) =
      rationalCharacterEval (G := (GroupScheme.baseChange (algebraBaseMap k L)).obj G)
        x ((baseChangeCoeffEquiv k L G).symm a) := rfl

omit [IsSepClosure k L] in
private theorem coeff_smul (a : P) (σ : L ≃ₐ[k] L) :
    (baseChangeCoeffEquiv k L G).symm (σ • a) =
      rationalConjugate k L G σ ((baseChangeCoeffEquiv k L G).symm a) := by
  apply (baseChangeCoeffEquiv k L G).injective
  rw [MulEquiv.apply_symm_apply, baseChangeCoeffEquiv_rationalConjugate,
    MulEquiv.apply_symm_apply]
  rfl

omit [IsSepClosure k L] in
theorem evaluation_galois (a : P) (σ : L ≃ₐ[k] L) (x : X) :
    evaluation k L G (σ • a) (ofAdd x) =
      Units.map σ.toMonoidHom (evaluation k L G a
        (ofAdd (rationalCharacters.galoisRepresentation k L G σ⁻¹ x))) := by
  rw [evaluation_apply, evaluation_apply, coeff_smul]
  exact rationalCharacterEval_rationalConjugate k L G σ x
    ((baseChangeCoeffEquiv k L G).symm a)

omit [IsSepClosure k L] in
private theorem top_surj : Function.Surjective
    (G.affinePointMap (CommAlgCat.ofHom (⊤ : IntermediateField k L).val)) := by
  let f : L →ₐ[k] (⊤ : IntermediateField k L) :=
    (AlgHom.id k L).codRestrict _ (fun _ => trivial)
  intro a
  refine ⟨G.affinePointMap (CommAlgCat.ofHom f) a, ?_⟩
  have h : CommAlgCat.ofHom f ≫ CommAlgCat.ofHom (⊤ : IntermediateField k L).val =
      𝟙 (CommAlgCat.of k L) := by ext x; rfl
  rw [← MonoidHom.comp_apply, ← affinePointMap_comp, h, affinePointMap_id]
  rfl

variable [LocallyOfFiniteType G.X.hom] [IsAffineHom G.X.hom] (hG : IsMultiplicativeType G)

include hG in
theorem evaluation_bijective : Function.Bijective (evaluation k L G) := by
  obtain ⟨hi, hr⟩ := multiplicativeTypeGaloisPoints k G hG L ⊤
  constructor
  · intro a b hab
    obtain ⟨a, rfl⟩ := top_surj k L G a
    obtain ⟨b, rfl⟩ := top_surj k L G b
    exact congrArg _ (hi (funext fun x => DFunLike.congr_fun hab (ofAdd x)))
  · intro f
    have hf : (fun x : X => f (ofAdd x)) ∈ Set.range (fun a => fun x : X =>
        rationalCharacterEval x ((baseChangeCoeffEquiv k L G).symm
          (G.affinePointMap (CommAlgCat.ofHom (⊤ : IntermediateField k L).val) a))) := by
      rw [hr]
      refine ⟨fun x y => map_mul f (ofAdd x) (ofAdd y), ?_⟩
      intro σ hσ x
      have he : σ = 1 := AlgEquiv.ext fun a => hσ a trivial
      rw [he, map_one]
      rfl
    obtain ⟨a, ha⟩ := hf
    exact ⟨G.affinePointMap (CommAlgCat.ofHom (⊤ : IntermediateField k L).val) a,
      MonoidHom.ext fun x => congrFun ha x.toAdd⟩

/-- Coordinates allowing a character module with torsion. -/
def evaluationEquiv (hG : IsMultiplicativeType G) : P ≃* (Multiplicative X →* Lˣ) :=
  MulEquiv.ofBijective (evaluation k L G) (evaluation_bijective k L G hG)

end Langlands.Endoscopy.GeometricTransfer.RealPhase
