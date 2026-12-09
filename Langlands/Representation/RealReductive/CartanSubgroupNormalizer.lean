import Langlands.Representation.RealReductive.CartanSubgroupPolar
import Langlands.Representation.RealReductive.SplitComponentProductProof
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! # Recovering a Cartan Lie algebra from its Cartan subgroup -/

open Langlands.LinearLieGroup NormedSpace

set_option autoImplicit false

universe u v

namespace Langlands.RealReductive.RealReductiveGroup

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

private theorem commute_of_forall_commute_exp {x y : A}
    (h : ∀ t : ℝ, Commute (NormedSpace.exp (t • x)) y) : Commute x y := by
  have hd : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • x)) x 0 := by
    simpa only [zero_smul, NormedSpace.exp_zero, one_mul] using
      hasDerivAt_exp_smul_const x (0 : ℝ)
  have hl := hd.mul_const y
  have hr := hd.const_mul y
  have he : (fun t : ℝ => NormedSpace.exp (t • x) * y) =
      (fun t : ℝ => y * NormedSpace.exp (t • x)) :=
    funext fun t => (h t).eq
  rw [he] at hl
  exact hl.unique hr

private theorem mem_of_commute_cartanSubalgebra {h : LieSubalgebra ℝ R.lieAlgebra}
    (hh : R.IsCartanSubalgebra h) {X : R.lieAlgebra}
    (hc : ∀ Y ∈ h, Commute (X : A) (Y : A)) : X ∈ h := by
  rw [← hh.self_normalizing]
  apply (h.mem_normalizer_iff X).mpr
  intro Y hY
  have he : ⁅X, Y⁆ = 0 := Subtype.ext (sub_eq_zero.mpr (hc Y hY).eq)
  rw [he]
  exact h.zero_mem

/-- Every Lie algebra element differs from an element of the Lie algebra of the zero group by
an element of the split centre, for a group of inner type. -/
theorem exists_sub_mem_lieZeroGroup (hI : R.IsInnerType) (X : R.lieAlgebra) :
    ∃ Y ∈ R.lieSplitComponent, X - Y ∈ R.lieZeroGroup := by
  obtain ⟨e, he⟩ := ((splitComponentProduct A G R).2.2 hI).1.2
  let z := e.symm (R.exp X)
  obtain ⟨Y, hY, heY⟩ := R.mem_splitComponent.mp z.2.property
  refine ⟨Y, hY, (R.mem_lieZeroGroup_iff_exp _).mpr ?_⟩
  have heX : R.exp X = (z.1 : G) * (z.2 : G) :=
    (e.apply_symm_apply _).symm.trans (he z)
  have hcomm := (R.commute_of_mem_lieSplitComponent hY X).symm.neg_right
  have h : R.exp (X - Y) = (z.1 : G) := by
    rw [sub_eq_add_neg, R.exp_add_of_commute hcomm, R.exp_neg, heX, heY, mul_inv_cancel_right]
  exact h.symm ▸ z.1.property

/-- For inner type, an abelian Cartan subalgebra is the common fixed subalgebra of its
Cartan subgroup in the zero group. -/
theorem mem_iff_fixedBy_cartanSubgroup (hI : R.IsInnerType)
    {h : LieSubalgebra ℝ R.lieAlgebra} (hh : R.IsCartanSubalgebra h)
    (hcomm : ∀ X ∈ h, ∀ Y ∈ h, Commute (X : A) (Y : A)) (X : R.lieAlgebra) :
    X ∈ h ↔ ∀ z ∈ R.cartanSubgroup h, R.adjoint (z : G) X = X := by
  refine ⟨fun hX z hz => R.mem_cartanSubgroup.mp hz X hX, fun hX => ?_⟩
  apply R.mem_of_commute_cartanSubalgebra hh
  intro Y hY
  obtain ⟨S, hS, hZS⟩ := R.exists_sub_mem_lieZeroGroup hI Y
  let Z := Y - S
  have hSh : S ∈ h :=
    R.mem_of_commute_cartanSubalgebra hh (fun T _ => R.commute_of_mem_lieSplitComponent hS T)
  have hZh : Z ∈ h := h.sub_mem hY hSh
  have hc : Commute (Z : A) (X : A) := by
    apply commute_of_forall_commute_exp
    intro t
    let z : R.zeroGroup := ⟨R.exp (t • Z), hZS t⟩
    have hz : z ∈ R.cartanSubgroup h := by
      apply R.mem_cartanSubgroup.mpr
      intro T hT
      apply (R.adjoint_eq_self_iff_commute _ _).mpr
      change Commute (R.toUnits (R.exp (t • Z)) : A) (T : A)
      rw [R.coe_toUnits_exp, SetLike.val_smul]
      exact ((hcomm Z hZh T hT).smul_left t).exp_left
    have hd := (R.adjoint_eq_self_iff_commute (z : G) X).mp (hX z hz)
    change Commute (R.toUnits (R.exp (t • Z)) : A) (X : A) at hd
    rwa [R.coe_toUnits_exp, SetLike.val_smul] at hd
  have he : Y = Z + S := (sub_add_cancel Y S).symm
  rw [he, AddMemClass.coe_add]
  exact hc.symm.add_right (R.commute_of_mem_lieSplitComponent hS X).symm

private theorem adjoint_conj_apply (g z : G) (X : R.lieAlgebra) :
    R.adjoint (g * z * g⁻¹) (R.adjoint g X) = R.adjoint g (R.adjoint z X) := by
  simp only [map_mul, map_inv, LinearEquiv.mul_apply]
  change R.adjoint g (R.adjoint z ((R.adjoint g).symm (R.adjoint g X))) =
    R.adjoint g (R.adjoint z X)
  rw [(R.adjoint g).symm_apply_apply]

/-- Conjugation of the Lie subalgebra induces conjugation of its Cartan subgroup. -/
theorem cartanSubgroup_conjSubalgebra (g : R.zeroGroup) (h : LieSubalgebra ℝ R.lieAlgebra) :
    R.cartanSubgroup (R.conjSubalgebra (g : G) h) =
      (R.cartanSubgroup h).map (MulAut.conj g).toMonoidHom := by
  ext z
  constructor
  · intro hz
    let w := g⁻¹ * z * g
    have hw : g * w * g⁻¹ = z := by dsimp [w]; group
    refine ⟨w, R.mem_cartanSubgroup.mpr ?_, hw⟩
    intro X hX
    apply (R.adjoint (g : G)).injective
    rw [← R.adjoint_conj_apply (g : G) (w : G), ← Subgroup.coe_inv, ← Subgroup.coe_mul,
      ← Subgroup.coe_mul, hw]
    exact R.mem_cartanSubgroup.mp hz _ ⟨X, hX, rfl⟩
  · rintro ⟨w, hw, rfl⟩
    apply R.mem_cartanSubgroup.mpr
    rintro _ ⟨X, hX, rfl⟩
    change R.adjoint ((g : G) * (w : G) * (g : G)⁻¹) (R.adjoint (g : G) X) =
      R.adjoint (g : G) X
    rw [R.adjoint_conj_apply, R.mem_cartanSubgroup.mp hw X hX]

/-- The stabilizer of a Lie subalgebra for the adjoint action of the zero group. -/
def cartanAdjointStabilizer (h : LieSubalgebra ℝ R.lieAlgebra) : Subgroup R.zeroGroup where
  carrier := {g | ∀ X : R.lieAlgebra, X ∈ h ↔ R.adjoint (g : G) X ∈ h}
  one_mem' := by
    change ∀ X : R.lieAlgebra, X ∈ h ↔ R.adjoint ((1 : R.zeroGroup) : G) X ∈ h
    rw [Subgroup.coe_one, map_one]
    intro X
    rfl
  mul_mem' {g z} hg hz X := by
    change X ∈ h ↔ R.adjoint (↑(g * z) : G) X ∈ h
    rw [Subgroup.coe_mul, map_mul, LinearEquiv.mul_apply]
    exact (hz X).trans (hg (R.adjoint (z : G) X))
  inv_mem' {g} hg X := by
    change X ∈ h ↔ R.adjoint (↑g⁻¹ : G) X ∈ h
    rw [Subgroup.coe_inv, map_inv]
    change X ∈ h ↔ (R.adjoint (g : G)).symm X ∈ h
    simpa only [LinearEquiv.apply_symm_apply] using (hg ((R.adjoint (g : G)).symm X)).symm

theorem mem_cartanAdjointStabilizer_iff (h : LieSubalgebra ℝ R.lieAlgebra) (g : R.zeroGroup) :
    g ∈ R.cartanAdjointStabilizer h ↔ R.conjSubalgebra (g : G) h = h := by
  change (∀ X : R.lieAlgebra, X ∈ h ↔ R.adjoint (g : G) X ∈ h) ↔ _
  constructor
  · intro hg
    refine le_antisymm ?_ ?_
    · rintro _ ⟨X, hX, rfl⟩
      exact (hg X).mp hX
    · intro X hX
      have he := (R.adjoint (g : G)).apply_symm_apply X
      refine ⟨(R.adjoint (g : G)).symm X, (hg _).mpr ?_, he⟩
      rwa [he]
  · intro hg X
    simpa only [hg] using
      (show X ∈ h ↔ R.adjoint (g : G) X ∈ R.conjSubalgebra (g : G) h from
        ⟨fun hX => ⟨X, hX, rfl⟩, fun ⟨Y, hY, he⟩ => (R.adjoint (g : G)).injective he ▸ hY⟩)

/-- For an abelian Cartan subalgebra in inner type, the normalizer of the Cartan subgroup
is the stabilizer of the Cartan subalgebra. -/
theorem mem_cartanNormalizer_iff (hI : R.IsInnerType)
    {h : LieSubalgebra ℝ R.lieAlgebra} (hh : R.IsCartanSubalgebra h)
    (hcomm : ∀ X ∈ h, ∀ Y ∈ h, Commute (X : A) (Y : A)) (g : R.zeroGroup) :
    g ∈ Subgroup.normalizer (R.cartanSubgroup h : Set R.zeroGroup) ↔
      R.conjSubalgebra (g : G) h = h := by
  refine ⟨fun hg => ?_, fun hg => Subgroup.mem_normalizer_iff_map_conj_eq.mpr ?_⟩
  · have le_of_mem (z : R.zeroGroup)
        (hz : z ∈ Subgroup.normalizer (R.cartanSubgroup h : Set R.zeroGroup)) :
        R.conjSubalgebra (z : G) h ≤ h := by
      rintro _ ⟨X, hX, rfl⟩
      apply (R.mem_iff_fixedBy_cartanSubgroup hI hh hcomm _).mpr
      intro w hw
      have hEq : R.cartanSubgroup (R.conjSubalgebra (z : G) h) = R.cartanSubgroup h :=
        (R.cartanSubgroup_conjSubalgebra z h).trans (Subgroup.mem_normalizer_iff_map_conj_eq.mp hz)
      rw [← hEq] at hw
      exact R.mem_cartanSubgroup.mp hw _ ⟨X, hX, rfl⟩
    refine le_antisymm (le_of_mem g hg) ?_
    intro X hX
    refine ⟨R.adjoint (↑g⁻¹ : G) X, le_of_mem g⁻¹ (Subgroup.inv_mem _ hg) ⟨X, hX, rfl⟩, ?_⟩
    change R.adjoint (g : G) (R.adjoint (↑g⁻¹ : G) X) = X
    rw [Subgroup.coe_inv, map_inv]
    exact (R.adjoint (g : G)).apply_symm_apply X
  · exact (R.cartanSubgroup_conjSubalgebra g h).symm.trans (congrArg R.cartanSubgroup hg)

theorem cartanAdjointStabilizer_eq_normalizer (hI : R.IsInnerType)
    {h : LieSubalgebra ℝ R.lieAlgebra} (hh : R.IsCartanSubalgebra h)
    (hcomm : ∀ X ∈ h, ∀ Y ∈ h, Commute (X : A) (Y : A)) :
    R.cartanAdjointStabilizer h = Subgroup.normalizer (R.cartanSubgroup h : Set R.zeroGroup) :=
  Subgroup.ext fun g =>
    (R.mem_cartanAdjointStabilizer_iff h g).trans (R.mem_cartanNormalizer_iff hI hh hcomm g).symm

end Langlands.RealReductive.RealReductiveGroup
