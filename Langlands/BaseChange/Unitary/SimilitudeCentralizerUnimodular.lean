import Langlands.BaseChange.Unitary.SimilitudeFixedSubgroupHaar
import Langlands.BaseChange.RegularTransferMeasures
import Langlands.BaseChange.TwistedOrbitalEquiv
import Langlands.GroupScheme.AffinePointBaseChangeSmooth
import Langlands.GroupScheme.IntegralModel.AffineWeilPoints
import Langlands.GroupScheme.Lie.InnerAdjoint
import Langlands.GroupScheme.Torus.GaloisNormUnit
import Langlands.GroupScheme.Torus.WeightBaseChange

/-! # Unimodularity from an invariant tangent pairing after scalar extension -/

noncomputable section

open AlgebraicGeometry CategoryTheory MeasureTheory.Measure Topology
open Langlands.Aubert.General Langlands.BaseChange Langlands.TraceFormula
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

namespace Langlands.GroupScheme

universe u

variable {k F : Type u} [Field k] [fF : NontriviallyNormedField F] [Algebra k F]

private local instance (priority := high) : TopologicalSpace F :=
  fF.toNormedField.toUniformSpace.toTopologicalSpace

private local instance (priority := high) : IsTopologicalRing F :=
  NonUnitalSeminormedRing.toIsTopologicalRing

variable [CompleteSpace F] [IsUltrametricDist F] [ProperSpace F] [SecondCountableTopology F]
  {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffine G.X.left] [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]

local notation "s" => Spec.algebraMap k F
local notation "G₀" => (GroupScheme.baseChange s).obj G
local notation "P" => CommAlgCat.of k F
local notation "P₀" => CommAlgCat.of F F

private local instance : IsAffineHom (G₀).X.hom := by
  change IsAffineHom (Limits.pullback.snd G.X.hom s)
  infer_instance

private local instance : IsAffine (G₀).X.left := isAffine_of_isAffineHom (G₀).X.hom

private local instance : LocallyOfFiniteType (G₀).X.hom := by
  change LocallyOfFiniteType (Limits.pullback.snd G.X.hom s)
  infer_instance

private local instance (R : Type u) [CommRing R] [Algebra R F] :
    TopologicalSpace (CommAlgCat.of R F) := inferInstanceAs (TopologicalSpace F)
private local instance (R : Type u) [CommRing R] [Algebra R F] :
    IsTopologicalRing (CommAlgCat.of R F) := inferInstanceAs (IsTopologicalRing F)
private local instance (R : Type u) [CommRing R] [Algebra R F] :
    T2Space (CommAlgCat.of R F) := inferInstanceAs (T2Space F)
private local instance : LocallyCompactSpace P₀ := inferInstanceAs (LocallyCompactSpace F)
private local instance : SecondCountableTopology P₀ := inferInstanceAs (SecondCountableTopology F)

private local instance : TopologicalSpace (G.affinePoints P) := G.affinePointsTopologicalSpace P
private local instance : IsTopologicalGroup (G.affinePoints P) := G.affinePointsIsTopologicalGroup P
private local instance : TopologicalSpace ((G₀).affinePoints P₀) := (G₀).affinePointsTopologicalSpace P₀
private local instance : IsTopologicalGroup ((G₀).affinePoints P₀) :=
  (G₀).affinePointsIsTopologicalGroup P₀
private local instance : T2Space ((G₀).affinePoints P₀) := (G₀).affinePointsT2Space P₀
private local instance : LocallyCompactSpace ((G₀).affinePoints P₀) :=
  (G₀).affinePointsLocallyCompactSpace P₀

local notation "E" => affinePointsBaseChangeContinuousMulEquiv k F F G
local notation "J" => Lie.kernelBaseChangeLinearEquiv k F G F
local notation "W" => Additive (lieKernel G F)
local notation "W₀" => Additive (lieKernel G₀ F)

omit [LocallyOfFiniteType G.X.hom] [CompleteSpace F] [IsUltrametricDist F]
  [ProperSpace F] [SecondCountableTopology F] in
private theorem kernelBaseChange_target (f : G ≅ G) (x : W₀) :
    J (Lie.targetEquiv ((GroupScheme.baseChange s).mapIso f) F x) =
      Lie.targetEquiv f F (J x) := by
  apply Additive.toMul.injective
  apply Subtype.ext
  exact Lie.affineBaseChangeEquiv_target k F f.hom x.toMul.val

omit [IsAffine G.X.left] [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] [CompleteSpace F]
  [IsUltrametricDist F] [ProperSpace F] [SecondCountableTopology F] in
theorem affinePointBaseChange_target (f : G ≅ G) (x : G.affinePoints P) :
    affinePointsBaseChangeMulEquiv k F F G (G.affinePointsTarget f.hom P x) =
      (G₀).affinePointsTarget ((GroupScheme.baseChange s).map f.hom) P₀
        (affinePointsBaseChangeMulEquiv k F F G x) := by
  apply (Lie.affineBaseChangeEquiv k F G F).injective
  change Lie.affineBaseChangeEquiv k F G F
      (affinePointsBaseChangeMulEquiv k F F G (x ≫ f.hom.hom.hom)) =
    Lie.affineBaseChangeEquiv k F G F
      (affinePointsBaseChangeMulEquiv k F F G x ≫ ((GroupScheme.baseChange s).map f.hom).hom.hom)
  rw [Lie.affineBaseChangeEquiv_target]
  exact (affineBaseChangeEquiv_affinePointsBaseChangeMulEquiv k F F G _).trans
    (congrArg (· ≫ f.hom.hom.hom)
      (affineBaseChangeEquiv_affinePointsBaseChangeMulEquiv k F F G x).symm)

omit [IsAffine G.X.left] [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  [CompleteSpace F] [IsUltrametricDist F] [ProperSpace F] [SecondCountableTopology F] in
theorem constantPoint_selfCoefficient (g : rationalPoints G₀) :
    (G₀).constantPoint g ((algSpec (CommRingCat.of F)).obj (Opposite.op P₀)) =
      AffineWeil.sectionsCoeffEquiv F G₀ g := by
  apply Over.OverMorphism.ext
  rw [AffineWeil.sectionsCoeffEquiv_left]
  simp [GroupScheme.constantPoint]
  exact Category.id_comp g.left

set_option maxHeartbeats 650000 in
set_option synthInstance.maxHeartbeats 80000 in
/-- Every twisted centralizer is unimodular when the twist and adjoint actions
preserve the same nondegenerate pairing on the tangent space over the coefficient field. -/
theorem modularCharacter_twistedCentralizer_eq_one_of_pairing [CharZero F]
    (f : G ≅ G) {B : LinearMap.BilinForm F W} (hB : B.Nondegenerate)
    (hf : ∀ x y, B (Lie.targetEquiv f F x) (Lie.targetEquiv f F y) = B x y)
    (hAd : ∀ g : G.affinePoints P, ∀ x y, B (adjoint G F g x) (adjoint G F g y) = B x y)
    (g : G.affinePoints P) (a : twistedCentralizer (G.affinePointsTarget f.hom P) g)
    [LocallyCompactSpace (twistedCentralizer (G.affinePointsTarget f.hom P) g)] :
    modularCharacter a = 1 := by
  let f₀ := (GroupScheme.baseChange s).mapIso f
  let θ₀ := (G₀).affinePointsTarget f₀.hom P₀
  let C := twistedCentralizer θ₀ (E g)
  have hC : IsClosed (C : Set ((G₀).affinePoints P₀)) :=
    isClosed_twistedCentralizer θ₀ ((G₀).continuous_affinePointsTarget P₀ f₀.hom) (E g)
  let : LocallyCompactSpace C := hC.locallyCompactSpace
  let e := twistedCentralizerEquiv E _ θ₀ (affinePointBaseChange_target f) g
  let b := (AffineWeil.sectionsCoeffEquiv F G₀).symm (E g)
  have hb : (G₀).constantPoint b ((algSpec (CommRingCat.of F)).obj (Opposite.op P₀)) = E g :=
    (constantPoint_selfCoefficient b).trans ((AffineWeil.sectionsCoeffEquiv F G₀).apply_symm_apply _)
  let B₀ := LinearMap.BilinForm.congr (J).symm B
  have hB₀ : B₀.Nondegenerate := hB.congr (J).symm
  have hAd₀ (p : (G₀).affinePoints P₀) (x y : W₀) :
      B₀ (adjoint G₀ F p x) (adjoint G₀ F p y) = B₀ x y := by
    change B (J (adjoint G₀ F p x)) (J (adjoint G₀ F p y)) = B (J x) (J y)
    rw [Lie.kernelBaseChangeLinearEquiv_adjoint k F G p x,
      Lie.kernelBaseChangeLinearEquiv_adjoint k F G p y]
    exact hAd (Lie.affineBaseChangeEquiv k F G F p) (J x) (J y)
  let ψ := f₀.trans ((G₀).innerIso b)
  have hfixed (p : (G₀).affinePoints P₀) :
      p ∈ C ↔ (G₀).affinePointsTarget ψ.hom P₀ p = p := by
    rw [mem_twistedCentralizer]
    change p⁻¹ * E g * θ₀ p = E g ↔
      p ≫ (f₀.hom ≫ ((G₀).innerIso b).hom).hom.hom = p
    rw [Grp.comp_hom_hom, ← Category.assoc, (G₀).comp_innerIso_hom, hb]
    change p⁻¹ * E g * θ₀ p = E g ↔ (E g) * θ₀ p * (E g)⁻¹ = p
    rw [mul_inv_eq_iff_eq_mul, mul_assoc (p⁻¹), inv_mul_eq_iff_eq_mul]
  have hψ (x y : W₀) :
      B₀ (Lie.targetEquiv ψ F x) (Lie.targetEquiv ψ F y) = B₀ x y := by
    change B₀ (Lie.targetMapLinear (f₀.hom ≫ ((G₀).innerIso b).hom) F x)
      (Lie.targetMapLinear (f₀.hom ≫ ((G₀).innerIso b).hom) F y) = B₀ x y
    simp only [Lie.targetMapLinear_comp, LinearMap.comp_apply, Lie.targetMapLinear_innerIso]
    rw [hb, hAd₀]
    change B (J (Lie.targetEquiv f₀ F x)) (J (Lie.targetEquiv f₀ F y)) = B (J x) (J y)
    rw [kernelBaseChange_target, kernelBaseChange_target]
    exact hf _ _
  exact (modularCharacter_continuousMulEquiv e a).symm.trans
    (modularCharacter_eq_one_of_fixedSubgroup_pairing ψ C hfixed hB₀ hψ
      (fun p => hAd₀ p.val) (e a))

end Langlands.GroupScheme
