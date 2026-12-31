import Langlands.Endoscopy.Weighted.FacetMotionIntegral
import Langlands.GroupScheme.GeneralLinearPointTopology
import Langlands.GroupScheme.Reductive.SplitIsogenyRigidityReduction
import Langlands.Endoscopy.Weighted.FacetGaloisBound
import Langlands.GroupScheme.Lie.AdjointTangentBracket
import Langlands.GroupScheme.Lie.ScalarExtensionCoordinates
import Langlands.GroupScheme.Rational.FiniteIndexPolynomialVanishing

/-! # Regular coefficients of the ambient adjoint action -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet.MotionIntegral

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard
open Langlands.GroupScheme LocalGalois.Separable GaloisPointComparison
open Langlands.AlgebraicGeometry.PointTopology
open scoped CategoryTheory.MonObj GeometricLie

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 150000

section Functions

variable {L : Type u} [Field L] {G H : GroupScheme (Spec (CommRingCat.of L))}

/-- Regular functions, viewed as functions of sections. -/
def Regular (f : rationalPoints G → L) : Prop :=
  ∃ a : Γ(G.X.left, ⊤), ∀ g, f g = G.affinePointEvaluation (CommAlgCat.of L L)
    (rationalCoeffEquiv L G g) a

namespace Regular

variable {f t : rationalPoints G → L}

theorem mul (hf : Regular f) (ht : Regular t) : Regular (fun g => f g * t g) := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := ht
  exact ⟨a * b, fun g => by simp only [map_mul, ha, hb]⟩

theorem sum {J : Type*} [Fintype J] (f : J → rationalPoints G → L)
    (hf : ∀ i, Regular (f i)) : Regular (fun g => ∑ i, f i g) := by
  unfold Regular at hf
  choose a ha using hf
  exact ⟨∑ i, a i, fun g => by rw [map_sum]; exact Finset.sum_congr rfl (fun i _ => ha i g)⟩

theorem const [IsAffine G.X.left] (x : L) : Regular (G := G) (fun _ => x) := by
  refine ⟨algebraMap L (AffineCoordinateRing L G.X) x, fun g => ?_⟩
  rw [rationalCoeffEquiv_eq]
  let φ : AffineCoordinateRing L G.X →ₐ[L] L :=
    affineSchemePointEquiv L G.X L (rationalPointEquiv L G.X g)
  exact (φ.commutes x).symm.trans (affineSchemePointEquiv_apply_eq_evaluation G _ _)

theorem inv (hf : Regular f) : Regular (fun g => f g⁻¹) := by
  obtain ⟨a, ha⟩ := hf
  refine ⟨ι[G.X].left.appTop a, fun g => ?_⟩
  dsimp only
  rw [ha, map_inv]
  rfl

theorem pullback {t' : rationalPoints H → L} (ht : Regular t') (j : G ⟶ H) :
    Regular (fun g => t' (rationalPoints.map j g)) := by
  obtain ⟨a, ha⟩ := ht
  refine ⟨j.hom.hom.left.appTop a, fun g => ?_⟩
  dsimp only
  rw [ha, rationalCoeffEquiv_map, affinePointsTarget_apply, affinePointEvaluation_postcomp]

/-- A coefficient vanishing wherever a second coefficient is nonzero
vanishes everywhere if that second one is nonzero at the identity. -/
theorem vanish [Infinite L] (hf : Regular f) (ht : Regular t) (hG : IsConnectedReductive G)
    (ht1 : t 1 ≠ 0) (h : ∀ g, f g * t g = 0) (g : rationalPoints G) : f g = 0 := by
  have : IsAffineHom G.X.hom := hG.isAffineHom
  have : Smooth G.X.hom := hG.smooth
  have : ConnectedSpace G.X.left := hG.connectedSpace
  have : IsLocallyNoetherian G.X.left := LocallyOfFiniteType.isLocallyNoetherian G.X.hom
  have : IsIntegral G.X.left := CharacterLatticeProof.isIntegral_of_smooth L G.X.hom
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := ht
  have hab : a * b = 0 := by
    apply RationalDensity.rationalPointsDetectFunctions_of_dense (X := G.X)
      (reductiveRationalPointDensity L G hG)
    intro x
    have he := h x
    rw [ha, hb, ← map_mul, affinePointEvaluation, rationalCoeffEquiv_left] at he
    apply (Scheme.ΓSpecIso (CommRingCat.of L)).commRingCatIsoToRingEquiv.injective
    rw [map_zero]
    exact he
  rcases mul_eq_zero.mp hab with h' | h'
  · rw [ha, h', map_zero]
  · exact (ht1 (by rw [hb, h', map_zero])).elim

private theorem matrix_entry {n : Type} [Fintype n] [DecidableEq n]
    (ρ : MatrixRepresentation G n) (i j : n) :
    Regular (fun g : rationalPoints G =>
      (ρ.affineMatrix (CommAlgCat.of L L) (rationalCoeffEquiv L G g)).val i j) := by
  refine ⟨ρ.hom.hom.left.appTop (GeneralLinear.entrySection n (CommRingCat.of L) i j),
    fun g => ?_⟩
  dsimp only
  rw [MatrixRepresentation.affineMatrix_apply, GeneralLinear.affinePointsEquiv_entry_evaluation,
    affinePointEvaluation_postcomp]

private theorem linear_eval {n : Type} [Fintype n] [DecidableEq n] [IsAffine G.X.left]
    (ρ : MatrixRepresentation G n) (v : n → L) (l : (n → L) →ₗ[L] L) :
    Regular (fun g : rationalPoints G =>
      l (ρ.affineAction (CommAlgCat.of L L) (rationalCoeffEquiv L G g) v)) := by
  let A (g : rationalPoints G) := (ρ.affineMatrix (CommAlgCat.of L L) (rationalCoeffEquiv L G g)).val
  have he (w : n → L) : l w = ∑ i, w i * l (Pi.single i 1) := by
    have h' : ∑ i, w i • (Pi.single i 1 : n → L) = w := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [← h']
    simp only [map_sum, map_smul, smul_eq_mul]
  conv => arg 1; ext g; rw [he]
  exact sum (fun i g => (∑ j, A g i j * v j) * l (Pi.single i 1)) fun i =>
    (sum (fun j g => A g i j * v j) fun j =>
      (matrix_entry ρ i j).mul (const (v j))).mul (const _)

theorem adjoint_eval [IsAffine G.X.left] [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    (v : Additive (lieKernel G L)) (l : Additive (lieKernel G L) →ₗ[L] L) :
    Regular (fun g : rationalPoints G => l (adjoint G L (rationalCoeffEquiv L G g) v)) := by
  let c := Lie.finiteCoordinates G
  let e := Lie.coordinateEquiv c L
  have h := linear_eval (Lie.adjointRepresentation c) (e v) (l.comp e.symm.toLinearMap)
  have he (g : rationalPoints G) : (Lie.adjointRepresentation c).affineAction
      (CommAlgCat.of L L) (rationalCoeffEquiv L G g) (e v) =
      e (adjoint G L (rationalCoeffEquiv L G g) v) :=
    Lie.adjointRepresentation_affineAction c _ _ _
  simpa only [he, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply] using h

end Regular
end Functions

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    {D : BasedDatum.{i,x,y}} {R R₀ : Set D.I} {k : Type r} [Field k] [Finite k]
    {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    {C : Chart R P} {C₀ : Chart R₀ P} {S : SplitChart R k}

local notation "K" => SeparableClosure F
local notation "O" => sepClosureIntegers F
local notation "extG" G => Functor.obj (GroupScheme.baseChange (algebraBaseMap F K)) G

/-- Restriction of the geometric adjoint action along a homomorphism. -/
def act {G H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom H.X.hom] (j : G ⟶ H) :
    GeometricLie.Points K G →* Module.End K (Additive (lieKernel H K)) :=
  (adjoint H K).comp (GeometricFixer.pointComp j K)

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem act_apply {G H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom H.X.hom]
    (j : G ⟶ H) (g : GeometricLie.Points K G) (X : Additive (lieKernel H K)) :
    act j g X = adjoint H K (g ≫ j.hom.hom) X := rfl

theorem regular_act (j : C.G ⟶ C₀.G) (v : Additive (lieKernel C₀.G K))
    (l : Additive (lieKernel C₀.G K) →ₗ[K] K) :
    Regular (fun g : rationalPoints (extG C.G) => l (act j ((sectionsEquiv C.G).symm g) v)) := by
  have hG := C₀.redG.baseChange_fieldPoint (algebraBaseMap F K)
  have : IsAffineHom (extG C₀.G).X.hom := hG.isAffineHom
  have : IsAffine (extG C₀.G).X.left := isAffine_of_isAffineHom (extG C₀.G).X.hom
  have : Smooth (extG C₀.G).X.hom := hG.smooth
  let e := Lie.kernelBaseChangeLinearEquiv F K C₀.G K
  let i := (GroupScheme.baseChange (algebraBaseMap F K)).map j
  have h := (Regular.adjoint_eval (e.symm v) (l.comp e.toLinearMap)).pullback i
  have he (g : rationalPoints (extG C.G)) :
      (l.comp e.toLinearMap) (adjoint (extG C₀.G) K
        (rationalCoeffEquiv K (extG C₀.G) (rationalPoints.map i g)) (e.symm v)) =
      l (act j ((sectionsEquiv C.G).symm g) v) := by
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe, rationalCoeffEquiv_map,
      affinePointsTarget_apply]
    unfold e i
    rw [Lie.kernelBaseChangeLinearEquiv_adjoint, LinearEquiv.apply_symm_apply,
      affineBaseChangeEquiv_comp_baseChange]
    rfl
  simpa only [he] using h

/-- Vanishing of a matrix coefficient can be tested on the nonvanishing
locus of a diagonal coefficient of the inverse action. -/
theorem zero_of_product (j : C.G ⟶ C₀.G) (a b : R₀)
    (h : ∀ g : GeometricLie.Points K C.G,
      (C₀.expand.symm (act j g (C₀.root a))).2 b *
      (C₀.expand.symm (act j g⁻¹ (C₀.root b))).2 b = 0)
    (g : GeometricLie.Points K C.G) : (C₀.expand.symm (act j g (C₀.root a))).2 b = 0 := by
  classical
  have ha := regular_act (C := C) (C₀ := C₀) j (C₀.root a) (Denominator.rootCoord C₀ b)
  have hb := regular_act (C := C) (C₀ := C₀) j (C₀.root b) (Denominator.rootCoord C₀ b)
  have hz := ha.vanish hb.inv (C.redG.baseChange_fieldPoint (algebraBaseMap F K))
    (by simp only [inv_one, map_one, Module.End.one_apply, Denominator.rootCoord_apply,
      Denominator.expand_symm_root, Pi.single_eq_same, ne_eq, one_ne_zero, not_false_eq_true])
    (fun x => by rw [map_inv]; exact h _) (sectionsEquiv C.G g)
  rw [MulEquiv.symm_apply_apply] at hz
  exact hz

/-- All matrix coefficients are bounded on the integral points of the
subgroup, even before preservation of the ambient lattice is known. -/
theorem bounded_act (j : C.G ⟶ C₀.G) (M : C.OriginModel S)
    (v : Additive (lieKernel C₀.G K)) (l : Additive (lieKernel C₀.G K) →ₗ[K] K) :
    ∃ b, ∀ g : GeometricLie.Points K C.G, sectionsEquiv C.G g ∈ M.model.integralPoints →
      sepClosureValuation F (l (act j g v)) ≤ b := by
  have : IsAffine (extG C.G).X.left := by
    change IsAffine (Limits.pullback C.G.X.hom (algebraBaseMap F K))
    infer_instance
  obtain ⟨a, ha⟩ := regular_act (C := C) (C₀ := C₀) j v l
  obtain ⟨b, hb⟩ := M.model.exists_valuation_bound (v := sepClosureValuation F)
    (fun r => r.property) a
  refine ⟨b, fun g hg => ?_⟩
  have he := ha (sectionsEquiv C.G g)
  dsimp only at he
  rw [MulEquiv.symm_apply_apply] at he
  rw [he]
  exact hb _ hg

end Langlands.Endoscopy.Weighted.Facet.MotionIntegral
