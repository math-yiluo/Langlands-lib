import Langlands.Endoscopy.Weighted.FacetMotionToralRigidity
import Langlands.Endoscopy.Weighted.FacetPositionDescentReduction
import Langlands.Endoscopy.Weighted.FacetPairedRankOne
import Langlands.Endoscopy.Weighted.FacetTransportProof
import Langlands.Endoscopy.Weighted.LeadingPositionsReductionProof
import Langlands.Endoscopy.Weighted.LeadingSubsystemProof
import Langlands.Endoscopy.Weighted.FacetLiftGradeProof

/-! # A tame toral vector with regular reduction -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard Plancherel
open Langlands.GroupScheme LocalGalois.Separable
open scoped CategoryTheory.MonObj GeometricLie RationalLie

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 150000

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A}
  {P : TameGrading B} {C : Chart R P} {t : Transport R k} {N : ℕ}

local notation "K" => SeparableClosure F
local notation "ord" => LocalField.algebraicExtensionAddValuation F (SeparableClosure F)
local notation "extG" G => Functor.obj (GroupScheme.baseChange (algebraBaseMap F K)) G

open private regular_residue from Langlands.Endoscopy.Weighted.FacetMotionToralRigidity

namespace Orbit

/-- An integral tame tangent with every root value a unit. -/
structure RegularLift (P : TameGrading B) (X : ToralPoint D K) : Prop where
  tame : ∀ χ, X χ ∈ B.tameField
  integral : ∀ χ, 0 ≤ ord (X χ)
  unit : ∀ a, ord (X (D.datum.root a)) = 0
  lift : ∃ Z : ToralPoint D B.tameField, X = B.geometricPoint Z ∧
    ∃ Y : ToralPoint D (AlgebraicClosure k), ToralRegular Y ∧ ∀ χ, HasLead P 0 (Z χ) (Y χ)

theorem exists_regular (P : TameGrading B) (hp : WaldspurgerGood N (ringChar k))
    (hr : Module.finrank ℤ D.X ≤ N) : ∃ X : ToralPoint D K, RegularLift P X := by
  obtain ⟨Y, hY⟩ := regular_residue hp hr
  obtain ⟨Z, hZ⟩ := exists_toral_lift (P := P) 0 Y (fun hd => (LiftGrade.tame_zero (k := k) hd).elim)
  refine ⟨B.geometricPoint Z, fun χ => (Z χ).property, fun χ => ?_, fun a => ?_, ⟨Z, rfl, Y, hY, hZ⟩⟩
  · change 0 ≤ ord (Z χ).val
    rw [← P.val_eq, ← ratToRealTop_zero]
    exact ratToRealTop_le_iff.mpr ((P.graded.mem_piece _ _).mp (hZ χ).choose)
  · let χ := D.datum.root a
    change ord (Z χ).val = 0
    obtain ⟨hm, he⟩ := hZ χ
    have hn : P.graded.reduce 0 ⟨Z χ, hm⟩ ≠ 0 := he.symm ▸ hY a
    rw [ne_eq, P.graded.ker_reduce, not_lt] at hn
    have hv : P.graded.val (Z χ) = 0 := le_antisymm hn ((P.graded.mem_piece _ _).mp hm)
    rw [← P.val_eq, hv]
    exact ratToRealTop_zero

theorem RegularLift.nonzero {X : ToralPoint D K} (hX : RegularLift P X) : ToralRegular X := by
  intro a h
  have hv := hX.unit a
  rw [h, AddValuation.map_zero] at hv
  exact WithTop.top_ne_coe (a := (0 : ℝ)) hv

theorem RegularLift.fixed {X : ToralPoint D K} (hX : RegularLift P X) (hC : C.Realizes t) :
    ∀ σ ∈ B.tameField.fixingSubgroup, σ • C.expand (X, 0) = C.expand (X, 0) := by
  intro σ hσ
  have hf := (IntermediateField.mem_fixingSubgroup_iff _ _).mp hσ
  rw [PositionDescent.smul_expand_of_fix hC σ (fun x => hf _ x.property)]
  have he : (galoisValues σ).comp X = X := LinearMap.ext fun χ => hf _ (hX.tame χ)
  simp [he]
  rfl

/-- Lie coordinates before and after conjugation by the chart element. -/
def toLie (C : Chart R P) : Additive (lieKernel (extG C.G) K) →ₗ[K] Additive (lieKernel C.G K) :=
  (adjoint C.G K C.g).comp (Lie.kernelBaseChangeLinearEquiv F K C.G K).toLinearMap

theorem toLie_injective (C : Chart R P) : Function.Injective (toLie C) := by
  intro V W h
  apply (Lie.kernelBaseChangeLinearEquiv F K C.G K).injective
  have e := congrArg (adjoint C.G K C.g⁻¹) h
  simp only [toLie, LinearMap.comp_apply, LinearEquiv.coe_coe, ← Module.End.mul_apply,
    ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply] at e
  exact e

theorem toLie_adjoint (C : Chart R P) (g : Lie.AffinePoints (extG C.G) K)
    (V : Additive (lieKernel (extG C.G) K)) :
    toLie C (adjoint (extG C.G) K g V) = adjoint C.G K (C.pinningToChart g) (toLie C V) := by
  simp only [toLie, LinearMap.comp_apply, LinearEquiv.coe_coe,
    Lie.kernelBaseChangeLinearEquiv_adjoint, Chart.pinningToChart, MulEquiv.trans_apply,
    MulAut.conj_apply, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel_right]

/-- The group centralizer on geometric points is contained in the chart torus. -/
theorem RegularLift.torus {X : ToralPoint D K} (hX : RegularLift P X) (hp : WaldspurgerGood N (ringChar k))
    (hr : Module.finrank ℤ D.X ≤ N) {g : GeometricLie.Points K C.G}
    (hg : adjoint C.G K g (C.expand (X, 0)) = C.expand (X, 0)) : ∃ h, g = C.point h := by
  obtain ⟨h, hh⟩ := C.regular_fixed_in_chart_torus (weyl_isUnit_of_good A C.L hp hr)
    (X := X) (fun a => hX.nonzero a) hg
  exact ⟨h, hh.symm⟩

/-- A single integral translate of the regular vector forces all integral toral
vectors into the same translated depth-zero bound. -/
theorem RegularLift.detect {X : ToralPoint D K} (hX : RegularLift P X)
    (hp : WaldspurgerGood N (ringChar k)) (hr : Module.finrank ℤ D.X ≤ N)
    {U : Set D.I} {W : Words U} (hn : C.NormalizedBy W)
    {v : ToralPoint D ℚ} {g : GeometricLie.Points K C.G}
    (hg : C.splitBound v 0 (adjoint C.G K g (C.expand (X, 0))))
    (T : ToralPoint D K) (hT : ∀ χ, 0 ≤ ord (T χ)) :
    C.splitBound v 0 (adjoint C.G K g (C.expand (T, 0))) := by
  have hbound : C.splitBound v 0 (C.expand (T, 0)) := by
    simp [Chart.splitBound, hT, AddValuation.map_zero]
  rcases isEmpty_or_nonempty D.I with he | ha
  · obtain ⟨b, hb⟩ := C.regular_fixed_in_chart_torus (weyl_isUnit_of_good A C.L hp hr)
      (X := 0) (g := g) (fun i => (he.false i.val).elim) (by rw [Prod.mk_zero_zero, map_zero, map_zero])
    rwa [← hb, C.adjoint_point_toral]
  let a := Classical.choice ha
  obtain ⟨Z, rfl, Y, hY, hZ⟩ := hX.lift
  have hL : LeadingPair P.graded R Z 0 0 Y := by
    refine ⟨⟨fun h => hY a (by rw [h, LinearMap.zero_apply]), hZ⟩, ?_, ?_, ?_⟩
    · intro i _
      refine iff_of_false (fun h => hX.nonzero i ?_) (fun hi => hY i hi.2)
      exact congrArg Subtype.val h
    · intro χ
      simp [AddValuation.map_zero]
    · exact fun i hi => (hY i hi.2).elim
  obtain ⟨q, hq, hs⟩ := leadingAbsolute_of_normalized leadingAbsolute C W hn
    (LeadingPositions.weylUnit C hp hr) hL v g⁻¹ (by simpa using hg)
  obtain ⟨b, rfl⟩ := hX.torus hp hr hq
  have hi := (C.splitStabilizer v).inv_mem hs
  rw [mul_inv_rev, inv_inv, inv_inv] at hi
  have h := (hi 0 (C.expand (T, 0))).mpr hbound
  rwa [map_mul, Module.End.mul_apply, C.adjoint_point_toral] at h

end Orbit
end Langlands.Endoscopy.Weighted.Facet
