import Langlands.Endoscopy.Weighted.FacetMotionRootSpace

/-! # Integrality of the ambient adjoint action from bounded powers -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

universe i x y r u

namespace MotionIntegral

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard
open Langlands.GroupScheme LocalGalois.Separable SubsystemMotion
open scoped CategoryTheory.MonObj Langlands.GroupScheme.Lie.FieldLie GeometricLie

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 150000

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {D : BasedDatum.{i,x,y}} {I R R₀ : Set D.I}
    {k : Type r} [Field k] [Finite k] {A : FieldFrame k F} {B : TameFrame A}
    {P : TameGrading B} {C : Chart R P} {C₀ : Chart R₀ P} {S : SplitChart R k}
    {N : ℕ} {W : Words I} {h : R ⊆ R₀} {j : C.G ⟶ C₀.G}

local notation "K" => SeparableClosure F
local notation "ν" => LocalField.algebraicExtensionAddValuation F K
attribute [local instance] rootsFinite

local notation "O" => sepClosureIntegers F
local notation "v" => sepClosureValuation F

/-- Roots on which the adjoint action compensates for multiplication by a
fixed scalar, typically one of absolute value greater than one. -/
def contracted (C₀ : Chart R₀ P) {G : GroupScheme (Spec (CommRingCat.of F))}
    (j : G ⟶ C₀.G) (x : GeometricLie.Points K G) (c : K) : Set R₀ :=
  {a | C₀.splitBound 0 0 (act j x (c • C₀.root a))}

private theorem root_bound (C : Chart R P) (a : R) : C.splitBound 0 0 (C.root a) := by
  rw [C.splitBound_root_iff]
  simp

private theorem coord_bound {X : Additive (lieKernel C.G K)} (hX : C.splitBound 0 0 X) (a : R) :
    0 ≤ ν ((C.expand.symm X).2 a) := by
  simpa [rootDepth] using hX.2 a

private theorem integral_inv (M : C.OriginModel S) {x : GeometricLie.Points K C.G}
    (hx : sectionsEquiv C.G x ∈ M.model.integralPoints) :
    sectionsEquiv C.G x⁻¹ ∈ M.model.integralPoints := by
  rw [map_inv]
  exact M.model.integralPoints.inv_mem hx

variable (hp : WaldspurgerGood N (ringChar k)) (hr : Module.finrank ℤ D.X ≤ N)
    (hn : C₀.NormalizedBy W) (hj : C₀.Restricts C h j) (M : C.OriginModel S)
    {x : GeometricLie.Points (SeparableClosure F) C.G} (hx : sectionsEquiv C.G x ∈ M.model.integralPoints)
    {c : (SeparableClosure F)}

include hp hr hn hj M hx in
theorem contracted_closed (hc : c ∉ O) : ClosedRoots h (contracted C₀ j x c) where
  disjoint a := by
    intro ha
    change C₀.splitBound 0 0 (act j x (c • C₀.root (Set.inclusion h a))) at ha
    rw [← hj.map_root, ← map_smul, act_map_bound hj M hx, C.splitBound_smul_root_iff] at ha
    exact hc ((mem_sepClosureIntegers_iff_addValuation c).mpr (by simpa [rootDepth] using ha))
  add a b d hb hd := by
    have ha : C₀.splitBound 0 0 (act j x (C₀.root (Set.inclusion h a))) := by
      rw [← hj.map_root, act_map_bound hj M hx]
      exact root_bound _ _
    change C₀.splitBound 0 0 (act j x (c • C₀.root b)) at hb
    change C₀.splitBound 0 0 (act j x (c • C₀.root d))
    have he := splitBound_lie hp hr hn 0 ha hb
    obtain ⟨z, hz, hbr⟩ := unit_triple hp hr hn (a := Set.inclusion h a) (b := b) (c := d) hd
    rw [zero_add, act_apply, act_apply, ← Lie.adjoint_lie, lie_smul, hbr, smul_comm c z,
      map_smul] at he
    have he' := FixesRational.splitBound_smul C₀ 0 (d' := 0) z⁻¹
      (by simpa using (inv_unit hz).ge) he
    rwa [inv_smul_smul₀ (FixesRational.ne_zero_of_addValuation_eq_zero hz)] at he'

include hp hr hn hj in
/-- The scaled action preserves the integral vectors supported on the
contracted roots. -/
private theorem step (hu : ClosedRoots h (contracted C₀ j x c))
    {X : Additive (lieKernel C₀.G K)} (hX : C₀.splitBound 0 0 X)
    (hs : X ∈ rootSpace C₀ (contracted C₀ j x c)) :
    C₀.splitBound 0 0 (act j x (c • X)) ∧
      act j x (c • X) ∈ rootSpace C₀ (contracted C₀ j x c) := by
  let U := contracted C₀ j x c
  have he : act j x (c • X) = ∑ a, (C₀.expand.symm X).2 a • act j x (c • C₀.root a) := by
    conv_lhs => rw [root_sum hs, Finset.smul_sum, map_sum]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [smul_comm c, map_smul]
  rw [he]
  constructor
  · apply FixesRational.splitBound_sum C₀ 0
    intro a _
    by_cases ha : a ∈ U
    · exact FixesRational.splitBound_smul C₀ 0 _ (d := 0)
        (by simpa using coord_bound hX a) ha
    · rw [(mem_rootSpace.mp hs).2 a ha, zero_smul]
      exact FixesRational.splitBound_zero _ _ _
  · apply Submodule.sum_mem
    intro a _
    by_cases ha : a ∈ U
    · rw [map_smul]
      exact (rootSpace C₀ U).smul_mem _ ((rootSpace C₀ U).smul_mem _
        (hu.act_root hp hr hn hj ha x))
    · rw [(mem_rootSpace.mp hs).2 a ha, zero_smul]
      exact Submodule.zero_mem _

include hp hr hn hj in
private theorem iterate (hu : ClosedRoots h (contracted C₀ j x c)) {a : R₀}
    (ha : a ∈ contracted C₀ j x c) (n : ℕ) :
    ∃ X ∈ rootSpace C₀ (contracted C₀ j x c), C₀.splitBound 0 0 X ∧
      act j (x⁻¹ ^ n) X = c ^ n • C₀.root a := by
  induction n with
  | zero => exact ⟨C₀.root a, root_mem C₀ ha, root_bound _ _, by simp⟩
  | succ n ih =>
    obtain ⟨X, hs, hX, he⟩ := ih
    obtain ⟨hY, ht⟩ := step hp hr hn hj hu hX hs
    refine ⟨_, ht, hY, ?_⟩
    rw [pow_succ, map_mul, Module.End.mul_apply, ← Module.End.mul_apply (act j x⁻¹),
      ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply, map_smul, he,
      smul_smul, pow_succ']

/-- A single bound works on all integral vectors with zero toral part
and all subgroup sections integral in the smaller model. -/
private theorem bounded_root_sum (j : C.G ⟶ C₀.G) (M : C.OriginModel S) (a : R₀) :
    ∃ b, ∀ (g : GeometricLie.Points K C.G), sectionsEquiv C.G g ∈ M.model.integralPoints →
      ∀ (U : Set R₀), ∀ X ∈ rootSpace C₀ U, C₀.splitBound 0 0 X →
        v (Denominator.rootCoord C₀ a (act j g X)) ≤ b := by
  classical
  choose f hf using fun b : R₀ => bounded_act (C := C) (C₀ := C₀) j M (C₀.root b)
    (Denominator.rootCoord C₀ a)
  refine ⟨Finset.univ.sup f, fun g hg U X hs hX => ?_⟩
  rw [root_sum hs, map_sum, map_sum]
  refine (sepClosureValuation F).map_sum_le (fun b hb => ?_)
  rw [map_smul, map_smul, smul_eq_mul, map_mul]
  have hz : v ((C₀.expand.symm X).2 b) ≤ 1 :=
    (mem_sepClosureIntegers_iff_addValuation _).mpr (coord_bound hX b)
  exact (mul_le_of_le_one_left zero_le hz).trans (Finset.le_sup_of_le hb (hf b g hg))

include hp hr hn hj M hx in
/-- If the scaled action takes a root into the ambient lattice, the scalar
was integral. Otherwise iteration contradicts boundedness of the inverse powers. -/
theorem scalar_integral {a : R₀} (ha : C₀.splitBound 0 0 (act j x (c • C₀.root a))) :
    c ∈ O := by
  classical
  by_contra hc
  have hu := contracted_closed hp hr hn hj M hx hc
  obtain ⟨b, hb⟩ := bounded_root_sum (C := C) (C₀ := C₀) j M a
  have hgt : 1 < v c := lt_of_not_ge hc
  obtain ⟨n, hlt⟩ := pow_unbounded_of_one_lt b hgt
  obtain ⟨X, hs, hX, he⟩ := iterate hp hr hn hj hu (a := a) ha n
  have hg : sectionsEquiv C.G (x⁻¹ ^ n) ∈ M.model.integralPoints := by
    rw [map_pow]
    exact M.model.integralPoints.pow_mem (integral_inv M hx) n
  have hle := hb _ hg _ X hs hX
  rw [he, map_smul, smul_eq_mul, Denominator.rootCoord_apply, Denominator.expand_symm_root] at hle
  simp only [Pi.single_eq_same, mul_one, map_pow] at hle
  exact hlt.not_ge hle

include hp hr hn hj M hx in
theorem bound_act {X : Additive (lieKernel C₀.G K)} (hX : C₀.splitBound 0 0 X) :
    C₀.splitBound 0 0 (act j x X) := by
  have hi := integral_inv M hx
  have hs := stable_pullback hp hr hn hj M hi
  have he : C₀.splitBound 0 0 (act j x⁻¹ (act j x X)) := by
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
    exact hX
  have ht := (act_toral_bound hj M hi _).mp (hs.toral hp hr he)
  refine ⟨?_, fun a => ?_⟩
  · simpa only [LinearEquiv.symm_apply_apply] using ht.1
  · have ha := scalar_integral hp hr hn hj M hi (hs.project hp hr he a)
    simpa [rootDepth] using (mem_sepClosureIntegers_iff_addValuation _).mp ha

end MotionIntegral

open MotionIntegral
open scoped CategoryTheory.MonObj GeometricLie

/-- Preservation of the ambient Lie lattice by the integral subgroup. -/
theorem originLieRestriction : OriginLieRestrictionStatement.{i,x,y,r,u} := by
  intro D I R R₀ k _ _ N hp hr F _ _ _ _ A B P W h C C₀ j S hn hj M x hx X
  refine ⟨fun hX => ?_, bound_act hp hr hn hj M hx⟩
  change C₀.splitBound 0 0 (act j x X) at hX
  have hi : sectionsEquiv C.G x⁻¹ ∈ M.model.integralPoints := by
    rw [map_inv]
    exact M.model.integralPoints.inv_mem hx
  have he := bound_act hp hr hn hj M hi hX
  rwa [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply] at he

/-- Integrality pulls back exactly at compatible chart origins. -/
theorem originIntegralRestriction : OriginIntegralRestrictionStatement.{i,x,y,r,u} :=
  originIntegralRestriction_of_lie originLieRestriction

end Langlands.Endoscopy.Weighted.Facet
