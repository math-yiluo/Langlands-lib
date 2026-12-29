import Langlands.Endoscopy.Weighted.FacetValuationShift
import Langlands.Endoscopy.Weighted.FacetOriginFrobeniusCoords
import Langlands.Endoscopy.Weighted.FacetHeightLawInputs

/-! # Recovering the action on grades from a valuation shift -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard
open Langlands.GroupScheme LocalGalois.Separable
open scoped CategoryTheory.MonObj GeometricLie RationalLie

universe i x y r u w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 140000

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
  {C : Chart R P} {v : ToralPoint D ℚ} {d : ℚ}

local notation "K" => SeparableClosure F
local notation "ν" => LocalField.algebraicExtensionAddValuation F (SeparableClosure F)
local notation "kbar" => AlgebraicClosure k

namespace OriginCoords

/-- The kernel of reduction after division by a scalar of value `d` is
independent of the scalar's leading unit. -/
private theorem residue_zero_iff {c : K} (hc : ν c = ((d : ℝ) : WithTop ℝ))
    (x : P.graded.piece d) :
    B.ReducesTo (x.val.val / c) 0 ↔ P.graded.reduce d x = 0 := by
  have hx : x.val.val / c ∈ sepClosureIntegers F := by
    rw [mem_sepClosureIntegers_iff_addValuation, nonneg_addValuation_div_iff hc, ← P.val_eq]
    exact ratToRealTop_le_iff.mpr ((P.graded.mem_piece _ _).mp x.property)
  have he : B.ReducesTo (x.val.val / c) 0 ↔ B.integerResidue ⟨_, hx⟩ = 0 :=
    ⟨fun h => h.choose_spec, fun h => ⟨hx, h⟩⟩
  rw [he, P.graded.ker_reduce]
  change B.extensionIntegersResidue (IsLocalRing.residue (sepClosureIntegers F) ⟨_, hx⟩) = 0 ↔ _
  rw [map_eq_zero_iff _ B.extensionIntegersResidue.injective, residue_eq_zero_iff_addValuation]
  change 0 < ν (x.val.val / c) ↔ _
  rw [pos_addValuation_div_iff hc, ← P.val_eq]
  exact ratToRealTop_lt_iff (a := (d : WithTop ℚ)) (b := P.graded.val x.val)

private theorem grade_eq_of_residue {c : K} (hc : ν c = ((d : ℝ) : WithTop ℝ))
    (x y : P.graded.piece d) {z : kbar}
    (hx : B.ReducesTo (x.val.val / c) z) (hy : B.ReducesTo (y.val.val / c) z) :
    P.graded.reduce d x = P.graded.reduce d y := by
  rw [← sub_eq_zero, ← map_sub]
  apply (residue_zero_iff hc (x - y)).mp
  obtain ⟨ix, ex⟩ := hx
  obtain ⟨iy, ey⟩ := hy
  change B.ReducesTo ((x.val.val - y.val.val) / c) 0
  rw [sub_div]
  refine ⟨sub_mem ix iy, ?_⟩
  exact (map_sub B.integerResidue ⟨_, ix⟩ ⟨_, iy⟩).trans (sub_eq_zero.mpr (ex.trans ey.symm))

variable {h : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp (SeparableClosure F)}
  {c : SeparableClosure F} {f : C.Coordinates}

private theorem root_divisor (hh : C.ValuationShift v h)
    (hc : ν c = ((d : ℝ) : WithTop ℝ)) (a : R) :
    ν (c / (Lie.characterValue (C.L.weight (D.datum.root a)) h : K)) =
      ((rootDepth v d a : ℝ) : WithTop ℝ) := by
  rw [AddValuation.map_div, hc, hh a, ← WithTop.LinearOrderedAddCommGroup.coe_sub,
    rootDepth, Rat.cast_sub]

private def scaled (h : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp K) (c : K)
    (X : RationalLie.Space C.G) : Additive (lieKernel C.G K) :=
  c⁻¹ • adjoint C.G K (C.point h) (GeometricLie.extend K C.G X).val

private theorem scaled_coords (X : f.lattice v d) (z : Residues R k) :
    B.ReducesCoords (C.expand.symm (scaled (C := C) h c X.val)) z ↔
      (∀ χ, B.ReducesTo (((f.coords X.val).1 χ).val / c) (z.1 χ)) ∧
      ∀ a : R, B.ReducesTo (((f.coords X.val).2 a).val /
        (c / (Lie.characterValue (C.L.weight (D.datum.root a)) h : K))) (z.2 a) := by
  rw [scaled, ← f.spec, C.adjoint_point_expand, map_smul, LinearEquiv.symm_apply_apply]
  refine and_congr (forall_congr' fun χ => ?_) (forall_congr' fun a => ?_)
  · rw [div_eq_inv_mul]
    rfl
  · change B.ReducesTo (c⁻¹ * ((Lie.characterValue (C.L.weight (D.datum.root a)) h : K) *
        ((f.coords X.val).2 a).val)) _ ↔ _
    rw [div_eq_inv_mul _ (c / _), inv_div, div_eq_inv_mul, mul_assoc]

private theorem exists_scaled (hh : C.ValuationShift v h)
    (hc : ν c = ((d : ℝ) : WithTop ℝ)) (X : f.lattice v d) :
    ∃ z, B.ReducesCoords (C.expand.symm (scaled (C := C) h c X.val)) z := by
  apply (bound_iff C _).mp
  have hb := (hh.splitBound_iff d _).mpr ((f.splitBound_iff v d X.val).mpr X.property)
  have hle {x : K} (hx : ((d : ℝ) : WithTop ℝ) ≤ ν x) : 0 ≤ ν (c⁻¹ * x) := by
    rw [← div_eq_inv_mul, nonneg_addValuation_div_iff hc]
    exact hx
  simp only [scaled, Chart.splitBound, map_smul, rootDepth, LinearMap.zero_apply, sub_zero,
    Rat.cast_zero, WithTop.coe_zero] at hb ⊢
  exact ⟨fun χ => hle (hb.1 χ), fun a => hle (hb.2 a)⟩

private theorem leading_eq_of_scaled (hh : C.ValuationShift v h)
    (hc : ν c = ((d : ℝ) : WithTop ℝ)) (X Y : f.lattice v d) {z : Residues R k}
    (hx : B.ReducesCoords (C.expand.symm (scaled (C := C) h c X.val)) z)
    (hy : B.ReducesCoords (C.expand.symm (scaled (C := C) h c Y.val)) z) :
    f.leading v d X = f.leading v d Y := by
  rw [scaled_coords X] at hx
  rw [scaled_coords Y] at hy
  refine Prod.ext (LinearMap.ext fun χ => ?_) (funext fun a => ?_)
  · exact grade_eq_of_residue hc (f.toralPiece v d X χ) (f.toralPiece v d Y χ)
      (hx.1 χ) (hy.1 χ)
  · exact grade_eq_of_residue (P := P) (root_divisor hh hc a)
      ⟨_, X.property.2 a⟩ ⟨_, Y.property.2 a⟩ (hx.2 a) (hy.2 a)

private theorem scaled_toral (hh : C.ValuationShift v h) (hd : ¬ ringChar k ∣ d.den)
    (X : f.lattice v d) (hx : (f.leading v d X).2 = 0) :
    B.ReducesCoords (C.expand.symm (scaled (C := C) h (B.power d hd) X.val))
      (f.leading v d X) := by
  rw [scaled_coords X]
  refine ⟨fun χ => reduces_normalized P hd (f.toralPiece v d X χ), ?_⟩
  intro a
  rw [hx]
  exact (residue_zero_iff (P := P) (root_divisor hh (B.addValuation_power d hd) a)
    ⟨_, X.property.2 a⟩).mpr (congrFun hx a)

variable {S : SplitChart R k} (M : C.OriginModel S) (hle : C.fixer v ≤ M.integral h)

private theorem scaled_adjoint (g : C.fixer v) (X Y : f.lattice v d)
    (he : Y.val = g.val • X.val) {z z' : Residues R k}
    (hx : B.ReducesCoords (C.expand.symm (scaled (C := C) h c X.val)) z)
    (hy : B.ReducesCoords (C.expand.symm (scaled (C := C) h c Y.val)) z') :
    S.expand z' = adjoint S.G kbar (M.fixerReduction h hle g) (S.expand z) := by
  let y := (Chart.OriginModel.conjugate (C.point h)).subgroupComap M.model.integralPoints
    (Subgroup.inclusion hle g)
  let s := (MonoidHom.ofInjective M.model.integralPointMap_injective).symm y
  have hs : (sectionsEquiv C.G).symm (M.model.integralPointMap s) =
      C.point h * geometricPoint C.G g.val * (C.point h)⁻¹ := by
    unfold s
    rw [MonoidHom.apply_ofInjective_symm]
    exact (sectionsEquiv C.G).symm_apply_apply _
  refine M.adjoint s _ _ _ hx ?_
  rw [scaled, hs, map_smul, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel_right,
    map_mul, Module.End.mul_apply]
  rw [scaled, he, C.extend_smul] at hy
  exact hy

end OriginCoords

namespace Inherited.At

open OriginCoords

variable {I T : Set D.I} {W : Words I} {t : Transport R k} {v₀ : ToralPoint D ℚ}
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {e : V ≃ₗ[ℝ] RealCocharacters D} {Y : Inherited t T W v₀ e P} {Z : Residual t v}
  (U : Y.At Z) {S : SplitChart R k} (M : Y.C.OriginModel S)
  {h : Lie.AffinePoints Y.C.p.toSplitPinning.torus.toGrp (SeparableClosure F)}
  (hh : Y.C.ValuationShift v h)

/-- At an arbitrary rational position, the shifted reduction determines all
the permutations on common grades. -/
theorem gradePerm_eq_of_fixerReduction (a b : U.compact.K)
    (hab : M.fixerReduction h (hh.fixer_le_integral M) ⟨a.val, (U.full _).mp a.property⟩ =
      M.fixerReduction h (hh.fixer_le_integral M) ⟨b.val, (U.full _).mp b.property⟩) :
    U.gradePerm a = U.gradePerm b := by
  funext d
  apply Equiv.ext
  intro z
  obtain ⟨X, rfl⟩ := Y.f.reduce_surjective v d t (U.compact.range_eq d) z
  refine (U.compact.equivariant d a X).symm.trans
    (Eq.trans ?_ (U.compact.equivariant d b X))
  obtain ⟨c, hc⟩ := exists_value B d
  let Xa : Y.f.lattice v d := ⟨_, U.compact.stable d a X⟩
  let Xb : Y.f.lattice v d := ⟨_, U.compact.stable d b X⟩
  obtain ⟨w, hw⟩ := exists_scaled hh hc X
  obtain ⟨wa, ha⟩ := exists_scaled hh hc Xa
  obtain ⟨wb, hb⟩ := exists_scaled hh hc Xb
  have ea := scaled_adjoint M (hh.fixer_le_integral M)
    ⟨a.val, (U.full _).mp a.property⟩ X Xa rfl hw ha
  have eb := scaled_adjoint M (hh.fixer_le_integral M)
    ⟨b.val, (U.full _).mp b.property⟩ X Xb rfl hw hb
  rw [hab] at ea
  have ew : wa = wb := S.expand.injective (ea.trans eb.symm)
  subst wb
  exact Subtype.ext (leading_eq_of_scaled hh hc Xa Xb ha hb)

/-- At tame depth the toral residue coordinates are unchanged by the
shift, even at a position with arbitrary root denominators. -/
theorem fixerReduction_fixes_toral (a : U.compact.K) (hd : ¬ ringChar k ∣ d.den)
    (z : t.grade v d) (hz : z.val.2 = 0) (ha : U.action d a z = z) :
    adjoint S.G kbar (M.fixerReduction h (hh.fixer_le_integral M)
      ⟨a.val, (U.full _).mp a.property⟩) (S.expand z.val) = S.expand z.val := by
  obtain ⟨X, rfl⟩ := Y.f.reduce_surjective v d t (U.compact.range_eq d) z
  let Xa : Y.f.lattice v d := ⟨_, U.compact.stable d a X⟩
  have he : Y.f.leading v d Xa = Y.f.leading v d X :=
    congrArg Subtype.val ((U.compact.equivariant d a X).trans ha)
  have hx := scaled_toral hh hd X hz
  have hxa := scaled_toral hh hd Xa (by rw [he]; exact hz)
  rw [he] at hxa
  exact (scaled_adjoint M (hh.fixer_le_integral M)
    ⟨a.val, (U.full _).mp a.property⟩ X Xa rfl hx hxa).symm

end Inherited.At
end Langlands.Endoscopy.Weighted.Facet
