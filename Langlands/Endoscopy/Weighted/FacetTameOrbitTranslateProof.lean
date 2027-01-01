import Langlands.Endoscopy.Weighted.FacetOrbitEliminate
import Langlands.Endoscopy.Weighted.FacetNormalizedIwasawa
import Langlands.Endoscopy.Weighted.FacetTameOrbitTranslate
import Langlands.Endoscopy.Weighted.FacetTameCoefficients
import Langlands.Endoscopy.Weighted.FacetToralDetectionProof
import Langlands.Endoscopy.Weighted.FacetRadicalProof
import Langlands.GroupScheme.Reductive.SplitBorelCell

/-! # Representing a geometric translate over the tame field -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard Plancherel
open Langlands.GroupScheme LocalGalois.Separable
open scoped CategoryTheory.MonObj GeometricLie RationalLie

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 150000

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A}
  {P : TameGrading B} {C : Chart R P} {t : Transport R k} {N : ℕ}

local notation "K" => SeparableClosure F
local notation "pin" => C.p.toSplitPinning
attribute [local instance] affineBaseChange rootsFinite

namespace Orbit

/-- The translated lattice contains a vector with prescribed integral toral part
and only positive-degree root components. -/
private theorem upper {X : ToralPoint D K} (hX : RegularLift P X)
    (hp : WaldspurgerGood N (ringChar k)) (hr : Module.finrank ℤ D.X ≤ N)
    {U : Set D.I} {W : Words U} (hn : C.NormalizedBy W)
    (ν : cocharacterLattice (pin).torus) (hν : IsGenericCocharacter (pin).inclusion ν)
    (v : ToralPoint D ℚ) (a : GeometricLie.Points K C.G) :
    ∃ z : R → K, (∀ b : R, C.pairedDegree ν (D.datum.root b) ≤ 0 → z b = 0) ∧
      C.splitBound v 0 (adjoint C.G K a (C.expand (X, z))) := by
  obtain ⟨b, u, hu, c, hc, ha⟩ := Chart.normalized_iwasawa hp hr hn ν hν v a⁻¹
  let H := C.expand (X, 0)
  have hH : H ∈ C.above (C.pairedDegree ν) 0 := by
    exact ⟨fun h => (lt_irrefl _ h).elim, fun i _ => by simp [H]⟩
  let Δ := adjoint C.G K (C.atChart u) H - H
  have hΔ : Δ ∈ C.above (C.pairedDegree ν) (0 + 1) := C.adjoint_sub_mem_above ν hu hH
  let z := (C.expand.symm Δ).2
  have e : adjoint C.G K (C.atChart u) H = C.expand (X, z) := by
    have eΔ : Δ = C.expand (0, z) := by
      apply C.expand.symm.injective
      rw [LinearEquiv.symm_apply_apply]
      exact Prod.ext (hΔ.1 (by decide)) rfl
    unfold Δ at eΔ
    rw [← sub_add_cancel (adjoint C.G K (C.atChart u) H) H, eΔ]
    simp [H, ← map_add, Prod.mk_add_mk]
  refine ⟨fun i => (Lie.characterValue (C.L.weight (D.datum.root i)) b : K) * z i, ?_, ?_⟩
  · intro i hi
    exact mul_eq_zero_of_right _ (hΔ.2 i (Int.lt_add_one_of_le hi))
  · have hmul : a * (C.point b * C.atChart u) = c⁻¹ := by
      rw [← mul_eq_one_iff_eq_inv, mul_assoc, ← ha, mul_inv_cancel]
    have hc' := (C.splitStabilizer v).inv_mem hc
    have hb : C.splitBound v 0 H := by simp [H, Chart.splitBound, hX.integral, AddValuation.map_zero]
    rw [← C.adjoint_point_expand, ← e, ← Module.End.mul_apply, ← map_mul,
      ← Module.End.mul_apply, ← map_mul, mul_assoc, hmul]
    exact (hc' 0 H).mpr hb

/-- Write supported chart coordinates as a sum over the chosen set. -/
private theorem expand_sum (C : Chart R P) (X : ToralPoint D K) (z : R → K) (S : Finset R)
    (hz : ∀ b ∉ S, z b = 0) :
    C.expand (X, z) = C.expand (X, 0) + ∑ i ∈ S, z i • C.root i := by
  rw [Finset.sum_subset (Finset.subset_univ S) (fun b _ hb => by rw [hz b hb, zero_smul]),
    show ∑ a, z a • C.root a = C.expand (0, z) from (C.roots z).symm, ← map_add, Prod.mk_add_mk, add_zero, zero_add]

private theorem fixed_upper {X : ToralPoint D K} (hX : RegularLift P X) (hC : C.Realizes t)
    {L : ℚ → Additive (lieKernel C.G K) → Prop} (hL : C.HasTamePresentation L)
    (S : Finset R) (z : R → K) (hz : ∀ b ∉ S, z b = 0) (he : L 0 (C.expand (X, z))) :
    ∃ y : R → K, (∀ b ∉ S, y b = 0) ∧ L 0 (C.expand (X, y)) ∧
      ∀ σ ∈ B.tameField.fixingSubgroup, σ • C.expand (X, y) = C.expand (X, y) := by
  classical
  rw [expand_sum C X z S hz] at he
  obtain ⟨b, hb, hb'⟩ := hL.exists_tame_coefficients (C.expand (X, 0)) C.root S z
    (hX.fixed hC) (fun i _ σ hσ => hC.tame σ (fun x =>
      (IntermediateField.mem_fixingSubgroup_iff _ _).mp hσ _ x.property) i) he
  let y := fun i => if i ∈ S then b i else 0
  have hy : ∀ i ∉ S, y i = 0 := fun i hi => ite_eq_right hi
  refine ⟨y, hy, ?_, ?_⟩
  · rw [expand_sum C X y S hy, Finset.sum_congr rfl
      (show ∀ i ∈ S, y i • C.root i = b i • C.root i from fun i hi => by simp [y, hi])]
    exact hb'
  · intro σ hσ
    have hf := (IntermediateField.mem_fixingSubgroup_iff _ _).mp hσ
    have h1 : (galoisValues σ).comp X = X := LinearMap.ext fun χ => hf _ (hX.tame χ)
    have h2 : (fun i => σ (y i)) = y := by
      funext i
      by_cases hi : i ∈ S
      · exact hf _ (by simpa [y, hi] using hb i hi)
      · rw [hy i hi, map_zero]
    rw [PositionDescent.smul_expand_of_fix hC σ (fun x => hf _ x.property), h1, h2]

end Orbit

/-- Descent of a translated filtration by means of a regular toral test vector. -/
theorem facetTameOrbitTranslate : FacetTameOrbitTranslateStatement.{i,x,y,r,u} := by
  classical
  intro D R U k _ _ N hp hr F _ _ _ _ A B P C W t hn ht v a L hL
  obtain ⟨X, hX⟩ := Orbit.exists_regular P hp hr
  let ν := C.p.toSplitPinning.positiveCocharacter
  obtain ⟨z, hz, he⟩ := Orbit.upper hX hp hr hn ν
    C.p.toSplitPinning.isGenericCocharacter_positiveCocharacter v a
  let S : Finset R := Finset.univ.filter fun i => 0 < C.pairedDegree ν (D.datum.root i)
  have hpos : ∀ i ∈ S, 0 < C.pairedDegree ν (D.datum.root i) := fun i hi =>
    (Finset.mem_filter.mp hi).2
  have hnpos : ∀ i ∉ S, C.pairedDegree ν (D.datum.root i) ≤ 0 := fun i hi =>
    le_of_not_gt fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
  obtain ⟨y, hy, he', hfix⟩ := Orbit.fixed_upper hX ht hL S z (fun i hi => hz i (hnpos i hi)) he
  obtain ⟨g, hg, hgy⟩ := Orbit.eliminate hX hp hr ht ν S y hpos
    (fun i hi j hj => (hnpos j hj).trans (hpos i hi).le) hy hfix
  have hbound : C.splitBound v 0 (adjoint C.G (SeparableClosure F) (a * g⁻¹) (C.expand (X, 0))) := by
    rw [← hgy, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel_right]
    exact he'
  obtain ⟨w, hw⟩ := facetToralDetection hp hr hn v (a * g⁻¹) (hX.detect hp hr hn hbound)
  refine ⟨g, w, hg, fun d Y => ?_⟩
  rw [← hw, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel_right]

end Langlands.Endoscopy.Weighted.Facet
