import Langlands.Endoscopy.GeometricTransfer.KRealCycles

/-! # From real cycle comparisons to shifts of regular matching rows -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace Langlands.Endoscopy.GeometricTransfer.KDiagram.OrbitRows
open Langlands.GroupScheme SimultaneousTransfer KFrame KOrbital RealCycles LocalDuality
open scoped SimultaneousTransfer.PointInstances Transfer.Archimedean RealStable

variable {K : MW.KSpace} {C : Data K} {Z : KDiagram C}
  {R : ∀ e i, (C i).Rows (Z.upper e).E} {p : K.points}
  {m : RegularModel (K.θ p.1) p.2} {hθ : FiniteGeometricOuterOrder (K.θ p.1)}
  {I J : Type} {a : I → Column K} {δ : J → Z.RegularRow R}
  (B : Z.OrbitRows R p m hθ a δ)
local notation "H" => (classSubgroup m hθ)
local notation "A" => (affinePoints m.full.toGrp (CommAlgCat.of ℝ (AlgebraicClosure ℝ)))

/-- The class assigned by the enumeration is that of any corrected transporter. -/
theorem coord_eq (i : I) (z : CentralCocycle K p) (hz : z.Represents (pointOf (a i))) :
    (B.coord i).val = z.toH1 m.toSemisimpleModel := by
  let x : {q // Z.inRow R (δ B.base) q} := ⟨a i, (B.reps B.base _).mpr ⟨i, rfl⟩⟩
  change (subgroupEquiv m hθ (label (B.orbit.point x))).val = _
  rw [label_eq (B.orbit.point x) (z := z) hz, subgroupEquiv_apply]

/-- The representative in the rational class of the base point. -/
def origin : I := B.coord.symm 1

/-- On the chosen columns the extension by zero always evaluates to a unit. -/
def unitFactor (j : J) (i : I) : ℂˣ :=
  Units.mk0 (Z.rowFactor R (δ j) (a i)) (B.nonzero j i)

/-- Relative factor formula on a row, including its normalization convention. -/
def Formula (s : Bool) (j : J) (b : Relative I) : Prop :=
  ∀ i, B.unitFactor j i / B.unitFactor j B.origin = Relative.orient s (b.factor B.origin i)

variable {B} {j k : J} {b : Relative I}

theorem Formula.prime {T : Transfer.FactorTerms I} (ht : b.Realizes B.origin T)
    (u : ℂˣ) (hu : ∀ i, B.unitFactor j i = u * T.prime i) : B.Formula false j b := by
  intro i
  rw [hu, hu, mul_div_mul_left_eq_div, ht.prime]
  rfl

theorem Formula.renormalized {T : Transfer.FactorTerms I} (ht : b.Realizes B.origin T)
    (u : ℂˣ) (hu : ∀ i, B.unitFactor j i = u * T.renormalized i) : B.Formula true j b := by
  intro i
  rw [hu, hu, mul_div_mul_left_eq_div, ht.renormalized]
  rfl

private theorem recover {x y z w u : ℂˣ} (h : x / y = u * (z / w)) :
    x = y / w * u * z := by
  rw [div_eq_mul_inv, div_eq_mul_inv] at h
  calc
    x = x * y⁻¹ * y := by rw [inv_mul_cancel_right]
    _ = _ := by rw [h, div_eq_mul_inv]; ac_rfl

theorem shift_of_ratios {χ : H →* ℂˣ} (h : ∀ i,
    B.unitFactor k i / B.unitFactor k B.origin =
    χ (B.coord i) * (B.unitFactor j i / B.unitFactor j B.origin)) : B.Shift χ j k := by
  refine ⟨B.unitFactor k B.origin / B.unitFactor j B.origin, fun i => ?_⟩
  exact congrArg Units.val (recover (h i))

variable (B)

/-- Columnwise comparison of a pair of rows. The same dual variation is used at
all columns. The transporter must represent the actual point of that column. -/
def CycleChange (D : Variation A) (j k : J) : Prop :=
  ∃ (s : Bool) (b r : Relative I), B.Formula s j b ∧ B.Formula s k r ∧
    ∀ i, r.rootRatio B.origin i = b.rootRatio B.origin i ∧
      ∃ z : CentralCocycle K p, z.Represents (pointOf (a i)) ∧
        D.Relates (r.term i) (b.term i) (z.liftCocycle m.toSemisimpleModel)

variable {B}

private theorem factor_at {D : Variation A} {r : Relative I} (i : I) (s : Bool)
    (z : CentralCocycle K p) (hz : z.Represents (pointOf (a i)))
    (he : r.rootRatio B.origin i = b.rootRatio B.origin i)
    (hc : D.Relates (r.term i) (b.term i) (z.liftCocycle m.toSemisimpleModel)) :
    Relative.orient s (r.factor B.origin i) =
      D.character (B.coord i).val * Relative.orient s (b.factor B.origin i) := by
  have hl : IsLocallyConstant (z.liftCocycle m.toSemisimpleModel).val := by
    let f : AlgebraicClosure ℝ →ₐ[ℝ] ℂ := IsAlgClosed.lift
    let : FiniteDimensional ℝ (AlgebraicClosure ℝ) :=
      FiniteDimensional.of_injective f.toLinearMap f.injective
    exact IsLocallyConstant.of_discrete _
  have e : (B.coord i).val = lcClass (z.liftCocycle m.toSemisimpleModel) hl :=
    B.coord_eq i z hz
  rw [e]
  exact Relative.factor_change (D := D) (c := z.liftCocycle m.toSemisimpleModel) i hl he hc s

theorem CycleChange.shift {D : Variation A} (h : B.CycleChange D j k) :
    B.Shift (D.character.comp (H).subtype) j k := by
  obtain ⟨s, b, r, hb, hr, h⟩ := h
  refine shift_of_ratios (B := B) (j := j) (k := k) (χ := D.character.comp (H).subtype) ?_
  intro i
  obtain ⟨he, z, hz, hc⟩ := h i
  rw [hr i, hb i]
  exact factor_at (D := D) (B := B) (b := b) (r := r) i s z hz he hc

theorem allows_of_cycles {D : Variation A} (h : ∀ j, ∃ k, B.CycleChange D j k) :
    B.Allows (D.character.comp (H).subtype) := by
  intro j
  obtain ⟨k, hk⟩ := h j
  exact ⟨k, CycleChange.shift (D := D) hk⟩

theorem separates_of_cycles (h : ∀ x : H, x ≠ 1 → ∃ D : Variation A,
    (∀ j, ∃ k, B.CycleChange D j k) ∧ D.character x.val = -1) : B.Separates := by
  apply B.signSeparation_iff.mp
  intro x hx
  obtain ⟨D, hd, he⟩ := h x hx
  exact ⟨D.character.comp (H).subtype, allows_of_cycles (D := D) hd, he⟩

end Langlands.Endoscopy.GeometricTransfer.KDiagram.OrbitRows
