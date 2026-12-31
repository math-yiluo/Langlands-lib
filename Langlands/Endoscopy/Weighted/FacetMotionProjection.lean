import Langlands.Endoscopy.Weighted.FacetMotionCoefficients
import Langlands.Endoscopy.Weighted.FacetBoundSeparation

/-! # Root projections from coroot actions at a single depth -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet.MotionIntegral

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard
open Langlands.GroupScheme LocalGalois.Separable SubsystemMotion
open scoped CategoryTheory.MonObj Langlands.GroupScheme.Lie.FieldLie GeometricLie

universe i x y r u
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

/-- A predicate on the ambient Lie algebra closed under integral linear
combinations and the adjoint actions of the chart coroots. -/
structure CorootStable (C : Chart R P) (Q : Additive (lieKernel C.G K) → Prop) : Prop where
  zero : Q 0
  add {X Y} : Q X → Q Y → Q (X + Y)
  scale (z : K) {X} : 0 ≤ ν z → Q X → Q (z • X)
  coroot (a : R) {X} : Q X → Q ⁅C.expand (toralCoroot K a, 0), X⁆

namespace CorootStable

variable {Q : Additive (lieKernel C.G (SeparableClosure F)) → Prop} (s : CorootStable C Q)
    {X Y : Additive (lieKernel C.G (SeparableClosure F))}

include s

theorem sub (hx : Q X) (hy : Q Y) : Q (X - Y) := by
  rw [sub_eq_add_neg, ← neg_one_smul K]
  exact s.add hx (s.scale _ (by simp [AddValuation.map_neg]) hy)

theorem sum (z : R → K) (hz : ∀ a, Q (z a • C.root a)) : Q (∑ a, z a • C.root a) := by
  classical
  suffices ∀ t : Finset R, Q (∑ a ∈ t, z a • C.root a) from this _
  intro t
  induction t using Finset.induction_on with
  | empty => simpa using s.zero
  | insert a t ha ih => rw [Finset.sum_insert ha]; exact s.add (hz a) ih

/-- Kill a finite set of coordinates, preserving one specified coefficient.
This is the coroot interpolation of `SubsystemMotion.Compatible` applied to
one additive subgroup at a time. -/
private theorem erase (hp : WaldspurgerGood N (ringChar k)) (hr : Module.finrank ℤ D.X ≤ N)
    (a : R) (z : R → K) (hz : Q (∑ i, z i • C.root i)) (t : Finset R) (ha : a ∉ t) :
    ∃ y : R → K, Q (∑ i, y i • C.root i) ∧ y a = z a ∧ ∀ b ∈ t, y b = 0 := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨z, hz, rfl, by simp⟩
  | insert b t hbt ih =>
    rw [Finset.mem_insert, not_or] at ha
    obtain ⟨y, hy, hya, hyt⟩ := ih ha.2
    obtain ⟨j, hj⟩ := separating_coroot A hp hr ha.1
    let w (i : R) := toralCoroot K j (D.datum.root i)
    let δ := w a - w b
    have hd : ν δ = 0 := hj
    have hw : 0 ≤ ν (w b) := by
      unfold w
      rw [toralCoroot_apply]
      exact zero_le_addValuation_intCast _ _
    refine ⟨fun i => δ⁻¹ * (w i - w b) * y i, ?_, ?_, ?_⟩
    · have he := s.scale _ (inv_unit hd).ge (s.sub (s.coroot j hy) (s.scale (w b) hw hy))
      rw [lie_sum, Finset.smul_sum, ← Finset.sum_sub_distrib, Finset.smul_sum] at he
      convert he using 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [lie_smul, toral_root, smul_smul, smul_smul, ← sub_smul, smul_smul]
      congr 1
      unfold w
      ring
    · dsimp only
      rw [show w a - w b = δ from rfl,
        inv_mul_cancel₀ (FixesRational.ne_zero_of_addValuation_eq_zero hd), one_mul, hya]
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · simp
      · simp only [hyt i hi, mul_zero]

theorem project (hp : WaldspurgerGood N (ringChar k)) (hr : Module.finrank ℤ D.X ≤ N)
    (hx : Q X) (a : R) : Q ((C.expand.symm X).2 a • C.root a) := by
  classical
  let z (i : R) := (C.expand.symm X).2 i * toralCoroot K a (D.datum.root i)
  have hz : Q (∑ i, z i • C.root i) := by
    have he := s.coroot a hx
    rw [decompose C X, lie_add, toral_toral, zero_add, lie_sum] at he
    simpa only [z, lie_smul, toral_root, smul_smul] using he
  obtain ⟨y, hy, hya, hys⟩ := s.erase hp hr a z hz (Finset.univ.erase a) (Finset.notMem_erase _ _)
  rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ a)
    (fun b hb hba => by rw [hys b (Finset.mem_erase.mpr ⟨hba, hb⟩), zero_smul]), hya] at hy
  unfold z at hy
  rw [toralCoroot_apply, RootPairing.root_coroot_two, mul_comm, ← smul_smul] at hy
  have h2 := ord_int A (n := 2) (by simpa using two_ne_zero_bar hp hr a)
  have h' := s.scale _ (inv_unit h2).ge hy
  rwa [inv_smul_smul₀ (FixesRational.ne_zero_of_addValuation_eq_zero h2)] at h'

theorem toral (hp : WaldspurgerGood N (ringChar k)) (hr : Module.finrank ℤ D.X ≤ N)
    (hx : Q X) : Q (C.expand ((C.expand.symm X).1, 0)) := by
  have he := s.sub hx (s.sum _ (s.project hp hr hx))
  conv at he => arg 1; lhs; rw [decompose C X]
  rwa [add_sub_cancel_right] at he

end CorootStable

/-- Equivariance of the differential of the inclusion. -/
theorem act_map (j : C.G ⟶ C₀.G) (x : GeometricLie.Points K C.G)
    (Y : Additive (lieKernel C.G K)) :
    act j x (Lie.targetMapLinear j K Y) = Lie.targetMapLinear j K (adjoint C.G K x Y) :=
  (SplitExistence.targetMapLinear_adjoint j K x Y).symm

theorem act_map_bound (hj : C₀.Restricts C h j) (M : C.OriginModel S)
    {x : GeometricLie.Points K C.G} (hx : sectionsEquiv C.G x ∈ M.model.integralPoints)
    (Y : Additive (lieKernel C.G K)) :
    C₀.splitBound 0 0 (act j x (Lie.targetMapLinear j K Y)) ↔ C.splitBound 0 0 Y := by
  have h₁ := ((M.mem_integralPoints _).mp hx).2
  rw [MulEquiv.symm_apply_apply] at h₁
  rw [act_map (C := C) (C₀ := C₀), hj.splitBound_map_iff]
  exact h₁ _

theorem act_toral_bound (hj : C₀.Restricts C h j) (M : C.OriginModel S)
    {x : GeometricLie.Points K C.G} (hx : sectionsEquiv C.G x ∈ M.model.integralPoints)
    (T : ToralPoint D K) :
    C₀.splitBound 0 0 (act j x (C₀.expand (T, 0))) ↔ C₀.splitBound 0 0 (C₀.expand (T, 0)) := by
  rw [← hj.map_toral, act_map_bound hj M hx, hj.splitBound_map_iff]

/-- The pullback of the origin lattice by an integral subgroup point is
stable under all ambient coroot actions since the torus is common. -/
theorem stable_pullback (hp : WaldspurgerGood N (ringChar k)) (hr : Module.finrank ℤ D.X ≤ N)
    (hn : C₀.NormalizedBy W) (hj : C₀.Restricts C h j) (M : C.OriginModel S)
    {x : GeometricLie.Points K C.G} (hx : sectionsEquiv C.G x ∈ M.model.integralPoints) :
    CorootStable C₀ (fun X => C₀.splitBound 0 0 (act j x X)) where
  zero := by rw [map_zero]; exact FixesRational.splitBound_zero C₀ 0 0
  add hx hy := by rw [map_add]; exact FixesRational.splitBound_add C₀ 0 hx hy
  scale z {X} hz hX := by
    rw [map_smul]
    exact FixesRational.splitBound_smul C₀ 0 z (by simpa using hz) hX
  coroot a {X} hX := by
    have he := (act_toral_bound hj M hx _).mpr (splitBound_coroot C₀ 0 a)
    have h' := splitBound_lie hp hr hn 0 he hX
    simpa only [zero_add, act_apply, Lie.adjoint_lie] using h'

end Langlands.Endoscopy.Weighted.Facet.MotionIntegral
