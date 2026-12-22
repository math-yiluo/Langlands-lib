import Langlands.Endoscopy.Weighted.FacetBase
import Langlands.Endoscopy.Weighted.FacetDenominatorProof
import Langlands.Endoscopy.Weighted.FacetWeightImageProof

/-! # Galois transport of geometric Lie filtrations -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet.Chart

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard
open LocalGalois.Separable Henniart.Laumon
open scoped CategoryTheory.MonObj GeometricLie

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 100000

attribute [local instance] rootsFinite

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A}
  {P : TameGrading B} (C : Chart R P) {t : Transport R k} {v w : ToralPoint D ℚ}

local notation "K" => SeparableClosure F
local notation "ν" => LocalField.algebraicExtensionAddValuation F (SeparableClosure F)

/-- Stability under the absolute Galois group at every rational depth. -/
def GaloisStable (v : ToralPoint D ℚ) : Prop :=
  ∀ (σ : Gal(K/F)) (d : ℚ) (X : Additive (lieKernel C.G K)),
    C.splitBound v d (σ • X) ↔ C.splitBound v d X

/-- A single geometric root line detects its own filtration threshold. -/
theorem splitBound_smul_root_iff (v : ToralPoint D ℚ) (d : ℚ) (c : K) (a : R) :
    C.splitBound v d (c • C.root a) ↔
      ((rootDepth v d a : ℝ) : WithTop ℝ) ≤ ν c := by
  classical
  rw [splitBound, map_smul, Denominator.expand_symm_root]
  simp only [Prod.smul_mk, smul_zero, LinearMap.zero_apply, AddValuation.map_zero, le_top,
    implies_true, true_and, Pi.smul_apply, smul_eq_mul]
  refine ⟨fun h => by simpa using h a, fun h b => ?_⟩
  by_cases hb : b = a
  · subst b
    simpa using h
  · simp [Pi.single_eq_of_ne hb]

theorem splitBound_root_iff (v : ToralPoint D ℚ) (d : ℚ) (a : R) :
    C.splitBound v d (C.root a) ↔ d ≤ v (D.datum.root a) := by
  have e := C.splitBound_smul_root_iff v d 1 a
  rw [one_smul, AddValuation.map_one, ← WithTop.coe_zero, WithTop.coe_le_coe,
    rootDepth, Rat.cast_sub, sub_nonpos, Rat.cast_le] at e
  exact e

/-- Geometric filtrations distinguish positions modulo the common kernel
of the roots, including when the root set is empty. -/
theorem splitBound_eq_iff :
    (∀ d X, C.splitBound w d X ↔ C.splitBound v d X) ↔
      ∀ a : R, w (D.datum.root a) = v (D.datum.root a) := by
  constructor
  · intro h a
    have e (d : ℚ) := h d (C.root a)
    simp only [splitBound_root_iff] at e
    exact le_antisymm ((e _).mp le_rfl) ((e _).mpr le_rfl)
  · intro h d X
    simp only [splitBound, rootDepth, h]

variable {C}

private theorem shift_val {τ : TameOperator k} {a : R}
    {c : P.graded.piece (t.shift τ a)} (hc : P.graded.reduce _ c = (t.residue τ a : AlgebraicClosure k)) :
    ν c.val.val = ((t.shift τ a : ℝ) : WithTop ℝ) := by
  have hv : P.graded.val c.val = ↑(t.shift τ a) := by
    refine le_antisymm (not_lt.mp fun h => ?_) ((P.graded.mem_piece _ _).mp c.property)
    exact (t.residue τ a).ne_zero (hc.symm.trans ((P.graded.ker_reduce _ _).mpr h))
  rw [← P.val_eq, hv, WithTop.map_coe]

/-- Valuation and geometric action of a root multiplier in a single formula. -/
theorem Realizes.root_multiplier {τ : TameOperator k} {σ : Gal(K/F)}
    (hC : C.Realizes t) (hσ : τ.RealizedBy B σ) (a : R) :
    ∃ c : K, ν c = ((t.shift τ a : ℝ) : WithTop ℝ) ∧
      σ • C.root a = c • C.root (t.index τ a) := by
  obtain ⟨c, hc, he⟩ := hC.multiplier τ σ hσ a
  exact ⟨c.val.val, shift_val hc, he⟩

private theorem toral_smul {τ : TameOperator k} {σ : Gal(K/F)}
    (hC : C.Realizes t) (hσ : τ.RealizedBy B σ) (X : Additive (lieKernel C.G K)) :
    (C.expand.symm (σ • X)).1 =
      changePoint (t.weight τ) (galoisValues σ) (C.expand.symm X).1 := by
  classical
  obtain ⟨⟨Y, z⟩, rfl⟩ := C.expand.surjective X
  choose c _ hc using hC.multiplier τ σ hσ
  have he : C.expand (Y, z) = C.expand (Y, 0) + ∑ a, z a • C.root a := by
    rw [show ∑ a, z a • C.root a = C.expand (0, z) from (C.roots z).symm,
      ← map_add, Prod.mk_add_mk, add_zero, zero_add]
  rw [LinearEquiv.symm_apply_apply, he, Denominator.galois_smul_eq, map_add, map_sum,
    ← Denominator.galois_smul_eq, hC.tangent τ σ hσ Y]
  simp only [LinearMap.map_smulₛₗ, ← Denominator.galois_smul_eq, hc, map_add, map_sum,
    map_smul, LinearEquiv.symm_apply_apply, Denominator.expand_symm_root,
    Prod.fst_add, Prod.fst_sum, Prod.smul_fst, smul_zero, Finset.sum_const_zero, add_zero]

private theorem root_val_smul {τ : TameOperator k} {σ : Gal(K/F)}
    (hC : C.Realizes t) (hσ : τ.RealizedBy B σ)
    (X : Additive (lieKernel C.G K)) (a : R) :
    ν ((C.expand.symm (σ • X)).2 (t.index τ a)) =
      ν ((C.expand.symm X).2 a) + ((t.shift τ a : ℝ) : WithTop ℝ) := by
  choose c hc he using hC.multiplier τ σ hσ
  rw [← Denominator.rootCoord_apply, Denominator.rootCoord_smul C hC hσ c he,
    AddValuation.map_mul, LocalField.algebraicExtensionAddValuation_invariant,
    Denominator.rootCoord_apply, shift_val (hc a)]

/-- The affine displacement is exactly what is needed for a Galois
element to carry the filtration at one position to that at another. -/
theorem Realizes.splitBound_smul_iff {τ : TameOperator k} {σ : Gal(K/F)}
    (hC : C.Realizes t) (hσ : τ.RealizedBy B σ) :
    (∀ (d : ℚ) (X : Additive (lieKernel C.G K)),
      C.splitBound w d (σ • X) ↔ C.splitBound v d X) ↔
      ∀ a : R, w (D.datum.root (t.index τ a)) + t.shift τ a = v (D.datum.root a) := by
  constructor
  · intro h a
    obtain ⟨c, hc, he⟩ := hC.root_multiplier hσ a
    have e (d : ℚ) := h d (C.root a)
    simp only [he, splitBound_smul_root_iff, hc, WithTop.coe_le_coe, Rat.cast_le,
      rootDepth, sub_le_iff_le_add', splitBound_root_iff] at e
    exact le_antisymm ((e _).mp le_rfl) ((e _).mpr le_rfl)
  · intro h d X
    rw [splitBound, splitBound, toral_smul hC hσ]
    apply and_congr
    · rw [(t.weight τ).surjective.forall]
      apply forall_congr'
      intro χ
      change (_ ≤ ν (σ ((C.expand.symm X).1 ((t.weight τ).symm (t.weight τ χ))))) ↔ _
      rw [LinearEquiv.symm_apply_apply, LocalField.algebraicExtensionAddValuation_invariant]
    · rw [(t.index τ).surjective.forall]
      apply forall_congr'
      intro a
      have hd : rootDepth w d (t.index τ a) = rootDepth v d a + t.shift τ a := by
        unfold rootDepth
        rw [← h a]
        abel
      rw [root_val_smul hC hσ, hd, Rat.cast_add, WithTop.coe_add]
      exact WithTop.add_le_add_iff_right (WithTop.coe_ne_top)

/-- The absolute Galois fixed-position equations recover precisely
the stable geometric Lie filtrations in the chart. -/
theorem Realizes.position_iff (hC : C.Realizes t) :
    t.Position v ↔ C.GaloisStable v := by
  constructor
  · intro h σ
    obtain ⟨τ, hσ⟩ := WeightImage.exists_realizedBy B σ
    exact (hC.splitBound_smul_iff hσ).mpr (h τ)
  · intro h τ
    obtain ⟨σ, hσ⟩ := WeightImage.exists_realizer B τ
    exact (hC.splitBound_smul_iff hσ).mp (h σ)

end Langlands.Endoscopy.Weighted.Facet.Chart
