import Langlands.Endoscopy.Weighted.FacetOriginParameterLevel
import Langlands.GroupScheme.Rational.WallCharacterSum

/-! # Character derivatives in tame coordinates -/

noncomputable section

open CategoryTheory AlgebraicGeometry IsLocalRing
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted.Facet.OriginFibre

open Langlands.GroupScheme LocalGalois.Separable Ngo Nonstandard
open scoped GeometricLie RationalLie

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 100000

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A}
  {P : TameGrading B} {C : Chart R P} {S : SplitChart R k} {t : Transport R k}
  {v : ToralPoint D ℚ} {h : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp (SeparableClosure F)}
  {a : GeometricLie.Points (SeparableClosure F) C.G}

local notation "K" => SeparableClosure F
local notation "O" => sepClosureIntegers F
local notation "extG" G => Functor.obj (GroupScheme.baseChange (algebraBaseMap F K)) G
local notation "pt" => GeometricLie.Points K C.G
local notation "V" => Additive (lieKernel C.G K)
local notation "e" => sectionsEquiv C.G

namespace ParameterLevel

open GaloisPointComparison Langlands.AlgebraicGeometry.PointTopology

local notation "chars" => rationalCharacters (extG C.G)
local notation "res" => characterRestrict C.p.toSplitPinning.inclusion
local notation "lat" => rationalCharacters.equivCharacterLattice C.p.toSplitPinning.torus
local notation "eval" => rationalCharacterEval

private theorem sections_conjugate (σ : Gal(K/F)) (s : rationalPoints (extG C.G)) :
    e (σ • (e).symm s) = rationalConjugate F K C.G σ s := by
  have he (z : rationalPoints (extG C.G)) :
      (e).symm z = baseChangeCoeffEquiv F K C.G z := by
    apply Over.OverMorphism.ext
    change (Lie.affineBaseChangeEquiv F K C.G K
      (AffineWeil.sectionsCoeffEquiv K (extG C.G) z)).left = _
    rw [Lie.affineBaseChangeEquiv_left, AffineWeil.sectionsCoeffEquiv_left,
      baseChangeCoeffEquiv_left]
  apply (e).symm.injective
  rw [MulEquiv.symm_apply_apply, he, he]
  exact (baseChangeCoeffEquiv_rationalConjugate F K C.G σ s).symm

private theorem eval_smul (σ : Gal(K/F)) (χ : chars) (g : pt) :
    (eval χ (e (σ • g)) : K) =
      σ (eval (rationalCharacters.galoisRepresentation F K C.G σ⁻¹ χ) (e g) : K) := by
  have he := sections_conjugate (C := C) σ (e g)
  rw [MulEquiv.symm_apply_apply] at he
  rw [he, rationalCharacterEval_rationalConjugate]
  rfl

private theorem eval_torus (χ : chars) (b : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp K) :
    eval χ (e (C.point b)) = Lie.characterValue (lat (res χ)) b := by
  rw [Chart.point, map_mul, map_mul, map_inv, map_mul, map_mul, map_inv,
    mul_comm (eval χ (e C.g)), mul_inv_cancel_right, rationalCharacterEval_eq_affineUnitsEquiv]
  have he (p : Lie.AffinePoints (extG C.G) K) :
      rationalPointEquiv K (extG C.G).X (e (Lie.affineBaseChangeEquiv F K C.G K p)) = p := by
    change rationalPointEquiv K (extG C.G).X ((AffineWeil.sectionsCoeffEquiv K (extG C.G)).symm
      ((Lie.affineBaseChangeEquiv F K C.G K).symm (Lie.affineBaseChangeEquiv F K C.G K p))) = _
    rw [MulEquiv.symm_apply_apply]
    apply Over.OverMorphism.ext
    rw [rationalPointEquiv_left, ← AffineWeil.sectionsCoeffEquiv_left,
      MulEquiv.apply_symm_apply]
  rw [he, GroupScheme.affinePointsTarget_apply, Category.assoc]
  rfl

private theorem Fixed.eval_char (hC : C.Realizes t) {σ : Gal(K/F)} (hf : Fixed t C h a σ)
    (χ : chars) (g : pt) : (eval χ (e (σ • g)) : K) = σ (eval χ (e g) : K) := by
  rw [eval_smul]
  suffices he : rationalCharacters.galoisRepresentation F K C.G σ⁻¹ χ = χ by rw [he]
  apply WallCharacterSum.characterRestrict_injective
    (C.redG.baseChange_fieldPoint (algebraBaseMap F K))
    (C.p.toSplitPinning.isMaximalTorus.isMaximalSplitTorus C.p.toSplitPinning.isSplitTorus)
  apply (lat).injective
  apply C.L.weight.symm.injective
  apply WeightImage.character_ext C
  intro b
  obtain ⟨τ, hτ⟩ := WeightImage.exists_realizedBy B σ
  obtain ⟨b', hb', he⟩ := hC.torus τ σ hτ b
  have hh' := he (C.L.weight.symm (lat (res χ)))
  rw [hf.wt τ hτ, show (1 : D.X ≃ₗ[ℤ] D.X) (C.L.weight.symm (lat (res χ))) =
    C.L.weight.symm (lat (res χ)) by rfl, LinearEquiv.apply_symm_apply] at hh'
  rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, ← eval_torus,
    ← eval_torus]
  apply σ.injective
  rw [← eval_smul, hb', eval_torus, eval_torus, hh']

private theorem eval_move (χ : chars) (p : pt) :
    eval χ (e (move C h a p)) = eval χ (e (a⁻¹ * p)) := by
  rw [move, map_mul, map_mul, map_inv, map_mul, map_mul, map_inv,
    mul_comm (eval χ (e (C.point h))), mul_inv_cancel_right]

variable (M : C.OriginModel S) (s : M.model.integralSections) (W : M.model.LieModule)

private theorem eval_twist_eq (χ : chars) (σ : Gal(K/F)) (p : rationalPoints (extG C.G)) :
    σ⁻¹ (eval χ (e (move C h a (σ • source C h a p))) : K) =
      σ⁻¹ (eval χ (e (move C h a (σ • a))) : K) *
        (eval (rationalCharacters.galoisRepresentation F K C.G σ⁻¹ χ) p : K) := by
  have hc (g u : pt) : eval χ (e (g * u * g⁻¹)) = eval χ (e u) := by
    rw [map_mul, map_mul, map_inv, map_mul, map_mul, map_inv, mul_comm (eval χ (e g)),
      mul_inv_cancel_right]
  rw [move_smul_source, map_mul, map_mul, hc, Units.val_mul, eval_smul,
    MulEquiv.apply_symm_apply, map_mul, ← AlgEquiv.mul_apply, inv_mul_cancel,
    AlgEquiv.one_apply]

private theorem eval_twist (χ : chars) (σ : Gal(K/F)) :
    ∃ w, HasJet M.model s W (fun p => σ⁻¹ (eval χ (e (move C h a (σ • source C h a p))) : K)) w := by
  rw [funext (eval_twist_eq (a := a) (h := h) χ σ)]
  exact ⟨_, jet_smul M.model s W _ (jet_character M.model s W _)⟩

theorem character_small (hdiv : CommutativeAlgebra.SeparableSectionDivisibilityStatement.{u})
    (hC : C.Realizes t) (hv : t.Position v) (hh : C.Shift v h)
    (ha : ∀ σ ∈ B.tameField.fixingSubgroup, σ • a = a)
    (hi : ∀ σ : Gal(K/F), e (move C h a (σ • a)) ∈ M.model.integralPoints)
    (hsmall : SmallOnTame B M.model (source C h a) s W) (χ : chars) :
    B.ReducesTo (MatrixRepresentation.characterTangentScalar χ (M.model.lieMap W).toMul) 0 := by
  have : Smooth M.model.group.X.hom := M.smooth
  have : Algebra.Smooth O (Lie.coordinateAlgebra M.model.group) :=
    Diagonalizable.FixedSubgroupSmoothAlgebraBridge.coordinateAlgebra_smooth M.model.group
  obtain ⟨H, ho, ht, hf⟩ := exists_level hC hh ha
  let p := M.model.integralPointMap s
  have hjet := jet_character M.model s W χ
  have hd : B.ReducesTo (MatrixRepresentation.characterTangentScalar χ (M.model.lieMap W).toMul *
      (eval χ p : K)) 0 := by
    refine test_jet B M.model (source C h a) s W hdiv hsmall
      (fun x => (eval χ (e (move C h a x)) : K)) H ho ht ?_ ?_ (eval_twist M s W χ) ?_
    · intro σ hσ g
      rw [eval_move, eval_move, ← (hf σ hσ).eval_char hC, smul_mul', smul_inv', (hf σ hσ).point]
    · exact fun σ y => ((M.mem_integralPoints _).mp (move_integral hC hv M hh hi σ y)).1 χ
    · simpa only [move_source, MulEquiv.apply_symm_apply] using hjet
  have hi' := ((M.mem_integralPoints p⁻¹).mp (M.model.integralPoints.inv_mem
    (show p ∈ M.model.integralPoints from ⟨s, rfl⟩))).1 χ
  have hr : B.ReducesTo (eval χ p⁻¹ : K) (B.integerResidue ⟨_, hi'⟩) := ⟨hi', rfl⟩
  have hd' := OriginCoords.reduces_mul hd hr
  rw [mul_assoc, ← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one,
    mul_one, zero_mul] at hd'
  exact hd'

end ParameterLevel
end Langlands.Endoscopy.Weighted.Facet.OriginFibre
