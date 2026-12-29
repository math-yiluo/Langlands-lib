import Langlands.Endoscopy.LieKernel.StationaryPhase
import Langlands.Endoscopy.LieKernel.RegularLocal
import Langlands.Endoscopy.LieKernel.CartanToral
import Langlands.Endoscopy.LieKernel.WeylCartanFacts

/-! # Rational critical points and Hessians of the orbital phase -/

noncomputable section

namespace Langlands.Endoscopy.LieKernel.StationaryAlgebra

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open Langlands.AlgebraicGeometry.PointTopology Filter _root_.Topology
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie Instances

universe u

set_option backward.isDefEq.respectTransparency false

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F]
  [LocallyOfFiniteType G.X.hom] in
/-- Membership in Lie centralizers is symmetric. -/
theorem mem_cartan_symm {y z : Space G} (h : z ∈ Cartan G y) : y ∈ Cartan G z := by
  have h' : ⁅y, z⁆ = 0 := LinearMap.mem_ker.mp h
  show ⁅z, y⁆ = 0
  rw [← lie_skew, h', neg_zero]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F] in
/-- Commuting regular elements have equal rational stabilizers. -/
theorem torus_eq {y z : Space G} (hy : Regular G y) (hz : Regular G z) (hzy : z ∈ Cartan G y) :
    torus G z = torus G y :=
  le_antisymm (CartanToral.torus_le hz (mem_cartan_symm hzy)) (CartanToral.torus_le hy hzy)

/-- Commuting regular elements have equal Lie centralizers. -/
theorem cartan_eq {y z : Space G} (hy : Regular G y) (hz : Regular G z) (hzy : z ∈ Cartan G y) :
    Cartan G z = Cartan G y :=
  (WeylCartanFacts.cartan_eq_iff_torus_eq hy hz).mpr (torus_eq hy hz hzy)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 100000 in
/-- Extend infinitesimal invariance at regular elements by linearity on lines through `x`. -/
theorem form_skew (hG : IsConnectedReductive G) (B : Pairing G) {x : Space G}
    (hx : Regular G x) (v w u : Space G) : B.form ⁅v, w⁆ u = -B.form w ⁅v, u⁆ := by
  have : IsModuleTopology F (Space G) := ⟨rfl⟩
  have : IsTopologicalAddGroup (Space G) := IsModuleTopology.isTopologicalAddGroup F _
  have : ContinuousSMul F (Space G) := IsModuleTopology.toContinuousSMul F _
  have hc : Continuous (fun a : F => x + a • v) :=
    continuous_const.add (continuous_id.smul continuous_const)
  obtain ⟨a, ha, ha0⟩ := WeylCartanFacts.exists_ne_zero_mem
    (((RegularLocal.isOpen_regular hG).preimage hc).mem_nhds (by
      change Regular G (x + (0 : F) • v)
      rwa [zero_smul, add_zero]))
  have h := OrbitMeasuresProof.form_skew B (show Regular G (x + a • v) from ha) w u
  simp only [add_lie, smul_lie, map_add, LinearMap.add_apply, map_smul,
    LinearMap.smul_apply, smul_eq_mul] at h
  apply mul_left_cancel₀ ha0
  linear_combination h - OrbitMeasuresProof.form_skew B hx w u

/-- The critical points form a finite set. Starting at one such point, all others
are obtained by the action of its rational torus normalizer. -/
theorem finite_intersection (hG : IsConnectedReductive G) {x y : Space G}
    (hx : Regular G x) (hy : Regular G y) :
    {z : Space G | z ∈ Cartan G y ∧ ∃ g : rationalPoints G, g • x = z}.Finite := by
  classical
  set S := {z : Space G | z ∈ Cartan G y ∧ ∃ g : rationalPoints G, g • x = z}
  rcases S.eq_empty_or_nonempty with h | ⟨z, hz, g, hg⟩
  · rw [h]
    exact Set.finite_empty
  have hreg : Regular G z := hg ▸ RegularLocal.regular_smul g hx
  have heq := cartan_eq hy hreg hz
  obtain ⟨E, hE⟩ := CartanToral.exists_finset hG hreg
  apply (E.finite_toSet.image (fun e => e • z)).subset
  rintro w ⟨hw, d, hd⟩
  let t := d * g⁻¹
  have ht : t • z = w := by rw [← hg, show t = d * g⁻¹ from rfl, mul_smul, inv_smul_smul, hd]
  have ht₁ : t • z ∈ Cartan G z := by rwa [ht, heq]
  have ht₂ : t⁻¹ • z ∈ Cartan G z :=
    (WeylCartanFacts.mem_cartan_smul t z).mp (mem_cartan_symm ht₁)
  obtain ⟨e, he, het⟩ := hE t (CartanToral.mem_normalizer hreg ht₁ ht₂)
  have hfix : (e⁻¹ * t) • z = z := het
  rw [mul_smul, inv_smul_eq_iff] at hfix
  exact ⟨e, he, hfix.symm.trans ht⟩

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 100000 in
/-- The Hessian descends through the common centralizer. -/
theorem exists_form (B : Pairing G) {y z : Space G} (hy : Regular G y) (hz : Regular G z)
    (hzy : z ∈ Cartan G y) :
    ∃ q : LinearMap.BilinForm F (Space G ⧸ Cartan G y), q.IsSymm ∧ q.Nondegenerate ∧
      ∀ h k : Space G, q ((Cartan G y).mkQ h) ((Cartan G y).mkQ k) = B.form ⁅h, z⁆ ⁅y, k⁆ := by
  have heq := cartan_eq hy hz hzy
  let D := fun (v : Space G) (hv : Cartan G y ≤ Cartan G v) =>
    (Cartan G y).liftQ (LieAlgebra.ad F (Space G) v) hv
  let q := B.form.comp (-(D z heq.ge)) (D y le_rfl)
  have hq : ∀ h k : Space G, q ((Cartan G y).mkQ h) ((Cartan G y).mkQ k) =
      B.form ⁅h, z⁆ ⁅y, k⁆ := by
    intro h k
    change B.form (-⁅z, h⁆) ⁅y, k⁆ = _
    rw [lie_skew]
  have hsym : q.IsSymm := by
    constructor
    intro v w
    obtain ⟨h, rfl⟩ := (Cartan G y).mkQ_surjective v
    obtain ⟨k, rfl⟩ := (Cartan G y).mkQ_surjective w
    have hzero : ⁅z, y⁆ = 0 := LinearMap.mem_ker.mp (mem_cartan_symm hzy)
    rw [hq, hq, ← lie_skew h z, map_neg, LinearMap.neg_apply, OrbitMeasuresProof.form_skew B hz,
      neg_neg, leibniz_lie z y k, hzero, zero_lie, zero_add, B.symmetric.eq h,
      OrbitMeasuresProof.form_skew B hy, ← lie_skew k z, map_neg, LinearMap.neg_apply]
  have hsep : ∀ v, (∀ w, q v w = 0) → v = 0 := by
    intro v hv
    obtain ⟨h, rfl⟩ := (Cartan G y).mkQ_surjective v
    have hmem : ⁅h, z⁆ ∈ Cartan G y := by
      show ⁅y, ⁅h, z⁆⁆ = 0
      apply B.nonsingular.1
      intro k
      rw [OrbitMeasuresProof.form_skew B hy, ← hq, hv, neg_zero]
    rw [← heq] at hmem
    have hzero : ⁅z, h⁆ = 0 := Submodule.disjoint_def.mp
      (OrbitMeasuresProof.cartan_disjoint_range hz) ⁅z, h⁆
      (show ⁅z, h⁆ ∈ Cartan G z by rw [← lie_skew]; exact (Cartan G z).neg_mem hmem) ⟨h, rfl⟩
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, ← heq]
    exact LinearMap.mem_ker.mpr hzero
  refine ⟨q, hsym, ⟨hsep, fun v hv => hsep v fun w => ?_⟩, hq⟩
  rw [hsym.eq]
  exact hv w

/-- The rational intersection and its quotient Hessians for a regular pair. -/
theorem exists_forms (hG : IsConnectedReductive G) (B : Pairing G) {x y : Space G}
    (hx : Regular G x) (hy : Regular G y) :
    let V := Space G ⧸ Cartan G y
    let π := (Cartan G y).mkQ
    ∃ (S : Finset (Space G)) (q : Space G → LinearMap.BilinForm F V),
      (∀ z, z ∈ S ↔ z ∈ Cartan G y ∧ ∃ g : rationalPoints G, g • x = z) ∧
      (∀ z ∈ S, (q z).IsSymm ∧ (q z).Nondegenerate ∧
        ∀ h k : Space G, q z (π h) (π k) = B.form ⁅h, z⁆ ⁅y, k⁆) := by
  classical
  let hfin := finite_intersection hG hx hy
  have hf : ∀ z ∈ hfin.toFinset, ∃ q : LinearMap.BilinForm F (Space G ⧸ Cartan G y),
      q.IsSymm ∧ q.Nondegenerate ∧ ∀ h k : Space G,
        q ((Cartan G y).mkQ h) ((Cartan G y).mkQ k) = B.form ⁅h, z⁆ ⁅y, k⁆ := by
    intro z hz
    obtain ⟨hzy, g, rfl⟩ := hfin.mem_toFinset.mp hz
    exact exists_form B hy (RegularLocal.regular_smul g hx) hzy
  choose! q hq using hf
  exact ⟨hfin.toFinset, q, fun _ => hfin.mem_toFinset, hq⟩

end Langlands.Endoscopy.LieKernel.StationaryAlgebra
