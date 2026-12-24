import Langlands.Endoscopy.Weighted.FacetOriginReduction
import Langlands.Endoscopy.Weighted.FacetFixedGradeProof
import Langlands.Endoscopy.Weighted.FacetRadicalProof
import Langlands.Endoscopy.Weighted.TameGradingProof

/-! # Equivariance of leading terms under the full fixer -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard
open Langlands.GroupScheme LocalGalois.Separable
open scoped CategoryTheory.MonObj GeometricLie RationalLie

universe i x y r u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 100000

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}

local notation "K" => SeparableClosure F

/-- Dividing a coefficient by the chosen power gives an integral element with
residue the graded reduction of the coefficient. -/
private theorem reduces_scaled (P : TameGrading B) {d : ℚ} (hd : ¬ ringChar k ∣ d.den)
    (x : P.graded.piece d) :
    B.ReducesTo ((B.power d hd)⁻¹ * x.val.val) (P.graded.reduce d x) := by
  obtain ⟨hx, he⟩ := P.reduce_eq d hd x
  rw [← div_eq_inv_mul]
  refine ⟨hx, ?_⟩
  change B.extensionIntegersResidue (IsLocalRing.residue (sepClosureIntegers F) _) = _
  rw [he]
  change B.residue ((fixedFieldResidueEquiv F).symm
    (fixedFieldResidueEquiv F (B.residue.symm _))) = _
  rw [RingEquiv.symm_apply_apply, RingEquiv.apply_symm_apply]

/-- The shift contributes the power at `s`, leaving the coefficient at depth
`d - s` to be divided by the power at that depth. -/
private theorem reduces_shifted (P : TameGrading B) {d s : ℚ}
    (hd : ¬ ringChar k ∣ d.den) (hs : ¬ ringChar k ∣ s.den) (x : P.graded.piece (d - s)) :
    B.ReducesTo ((B.power d hd)⁻¹ * (B.power s hs * x.val.val))
      (P.graded.reduce (d - s) x) := by
  have ht : ¬ ringChar k ∣ (d - s).den := by
    rw [sub_eq_add_neg]
    exact not_dvd_den_add hd (by simpa using hs)
  have hpow : B.power d hd = B.power s hs * B.power (d - s) ht := by
    rw [← B.power_add hs ht]
    congr 1
    exact (add_sub_cancel _ _).symm
  rw [hpow, mul_inv_rev, mul_assoc, inv_mul_cancel_left₀ (B.power_ne_zero s hs)]
  exact reduces_scaled P ht x

variable {C : Chart R P} {v : ToralPoint D ℚ} {d : ℚ}

/-- At tame depth, the scaled shift of a lattice vector has integral chart
coordinates with exactly the prescribed leading terms. -/
private theorem reduces_leading
    {h : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp K}
    (hh : C.Shift v h) (hd : ¬ ringChar k ∣ d.den)
    (f : C.Coordinates) (X : f.lattice v d) :
    B.ReducesCoords (C.expand.symm ((B.power d hd)⁻¹ •
      adjoint C.G K (C.point h) (GeometricLie.extend K C.G X.val).val)) (f.leading v d X) := by
  rw [← f.spec, C.adjoint_point_expand, map_smul, LinearEquiv.symm_apply_apply]
  constructor
  · intro χ
    exact reduces_scaled P hd (f.toralPiece v d X χ)
  · intro a
    obtain ⟨hs, he⟩ := hh a
    change B.ReducesTo ((B.power d hd)⁻¹ *
      ((Lie.characterValue (C.L.weight (D.datum.root a)) h : K) * ((f.coords X.val).2 a).val)) _
    rw [he]
    exact reduces_shifted P hd hs ⟨(f.coords X.val).2 a, X.property.2 a⟩

/-- If the depth is outside the tame value group then so is each root depth. -/
private theorem grade_eq_zero
    {h : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp K}
    (hh : C.Shift v h) (hd : ringChar k ∣ d.den)
    {t : Transport R k} {z : Residues R k} (hz : z ∈ t.grade v d) : z = 0 := by
  refine Prod.ext (hz.1 hd) (funext fun a => hz.2.1 a ?_)
  by_contra ht
  obtain ⟨hs, -⟩ := hh a
  have hu := not_dvd_den_add ht hs
  rw [rootDepth, sub_add_cancel] at hu
  exact hu hd

/-- Lift the conjugate to the integral section used by the fixer reduction. -/
private theorem exists_fixer_section {S : SplitChart R k} (M : C.OriginModel S)
    {h : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp K}
    (hle : C.fixer v ≤ M.integral h) (g : C.fixer v) :
    ∃ s : M.model.integralSections,
      (sectionsEquiv C.G).symm (M.model.integralPointMap s) =
        C.point h * geometricPoint C.G g.val * (C.point h)⁻¹ ∧
      M.special (M.model.reduction s) = M.fixerReduction h hle g := by
  let y := (Chart.OriginModel.conjugate (C.point h)).subgroupComap M.model.integralPoints
    (Subgroup.inclusion hle g)
  refine ⟨(MonoidHom.ofInjective M.model.integralPointMap_injective).symm y, ?_, rfl⟩
  rw [MonoidHom.apply_ofInjective_symm]
  exact (sectionsEquiv C.G).symm_apply_apply _

/-- The split leading terms intertwine the full fixer action and its reduction. -/
theorem originEquivariant : OriginEquivariantStatement.{i,x,y,r,u} := by
  intro D R k _ _ F _ _ _ _ A B P C S M t v h hle hh f d g X Y hY hx hy
  by_cases hd : ringChar k ∣ d.den
  · have hx0 := grade_eq_zero hh hd hx
    have hy0 := grade_eq_zero hh hd hy
    rw [hx0, hy0, map_zero, map_zero]
  obtain ⟨s, hs, hred⟩ := exists_fixer_section M hle g
  rw [← hred]
  refine M.adjoint s _ _ _ (reduces_leading hh hd f X) ?_
  rw [hs, map_smul, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel_right,
    map_mul, Module.End.mul_apply]
  have hy' := reduces_leading hh hd f Y
  rw [hY, C.extend_smul] at hy'
  exact hy'

end Langlands.Endoscopy.Weighted.Facet
