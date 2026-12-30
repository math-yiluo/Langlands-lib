import Langlands.Endoscopy.Weighted.FacetNonTameShift
import Langlands.Endoscopy.Weighted.FacetNonTameTorus
import Langlands.Endoscopy.Weighted.FacetPositionDescentReduction
import Langlands.Endoscopy.Weighted.FacetLiftGradeProof

/-! # Support after scaling and reduction at the origin -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet.Wild

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard
open Langlands.GroupScheme LocalGalois.Separable
open scoped CategoryTheory.MonObj GeometricLie RationalLie Classical

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 100000

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A}
  {P : TameGrading B} {C : Chart R P} {S : SplitChart R k}
  {v : ToralPoint D ℚ} {d : ℚ} {t : Transport R k}

local notation "K" => SeparableClosure F
local notation "O" => sepClosureIntegers F
local notation "ν" => LocalField.algebraicExtensionAddValuation F (SeparableClosure F)
local notation "kbar" => AlgebraicClosure k

attribute [local instance] affineBaseChange

private theorem integral_iff (C : Chart R P) (X : Additive (lieKernel C.G K)) :
    C.splitBound 0 0 X ↔ ∃ Z : Residues R k, B.ReducesCoords (C.expand.symm X) Z := by
  simp only [Chart.splitBound, rootDepth, LinearMap.zero_apply, sub_zero, Rat.cast_zero,
    WithTop.coe_zero, ← mem_sepClosureIntegers_iff_addValuation]
  constructor
  · rintro ⟨hX, hx⟩
    let V : D.X →ₗ[ℤ] O :=
      { toFun := fun χ => ⟨(C.expand.symm X).1 χ, hX χ⟩
        map_add' := fun χ ψ => Subtype.ext (map_add (C.expand.symm X).1 χ ψ)
        map_smul' := fun n χ => Subtype.ext (map_smul (C.expand.symm X).1 n χ) }
    exact ⟨(B.integerResidue.toAddMonoidHom.toIntLinearMap.comp V,
      fun a => B.integerResidue ⟨_, hx a⟩), fun χ => ⟨hX χ, rfl⟩, fun a => ⟨hx a, rfl⟩⟩
  · rintro ⟨Z, hZ, hz⟩
    exact ⟨fun χ => (hZ χ).choose, fun a => (hz a).choose⟩

private theorem reduces_nonzero {y c : K} {z : kbar}
    (hc : ν c = ((d : ℝ) : WithTop ℝ)) (hz : B.ReducesTo (c⁻¹ * y) z) :
    z ≠ 0 ↔ ν y = ((d : ℝ) : WithTop ℝ) := by
  rw [← div_eq_inv_mul] at hz
  obtain ⟨hi, rfl⟩ := hz
  have hle := (nonneg_addValuation_div_iff hc).mp
    ((mem_sepClosureIntegers_iff_addValuation _).mp hi)
  change B.extensionIntegersResidue (IsLocalRing.residue O ⟨y / c, hi⟩) ≠ 0 ↔ _
  rw [ne_eq, map_eq_zero_iff _ B.extensionIntegersResidue.injective,
    residue_eq_zero_iff_addValuation, pos_addValuation_div_iff hc, not_lt]
  exact ⟨fun h => le_antisymm h hle, fun h => h.le⟩

variable {h : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp (SeparableClosure F)}
  {c : SeparableClosure F}

/-- Residues of a geometric vector after conjugation by the shifting torus point
and division by a scalar of the desired value. -/
def Reduced (C : Chart R P) (h : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp K)
    (c : K) (X : Additive (lieKernel C.G K)) (Z : Residues R k) : Prop :=
  B.ReducesCoords (C.expand.symm (c⁻¹ • adjoint C.G K (C.point h) X)) Z

/-- The scaled vector is integral when the original vector is bounded at depth `d`. -/
private theorem exists_reduced (hh : C.ValuationShift v h) (hc : ν c = ((d : ℝ) : WithTop ℝ))
    {X : Additive (lieKernel C.G K)} (hX : C.splitBound v d X) : ∃ Z, Reduced C h c X Z := by
  apply (integral_iff C _).mp
  have hY := (hh.splitBound_iff d X).mpr hX
  simp only [Chart.splitBound, rootDepth, LinearMap.zero_apply, sub_zero] at hY ⊢
  simp only [map_smul, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, LinearMap.smul_apply,
    smul_eq_mul, ← div_eq_inv_mul, Rat.cast_zero, WithTop.coe_zero,
    nonneg_addValuation_div_iff hc]
  exact hY

/-- Nonzero blocks of the reduction detect the original exact valuation bounds. -/
def ExactAt (C : Chart R P) (v : ToralPoint D ℚ) (d : ℚ) (X : Additive (lieKernel C.G K)) :
    Option R → Prop
  | none => ∃ χ, ν ((C.expand.symm X).1 χ) = ((d : ℝ) : WithTop ℝ)
  | some a => ν ((C.expand.symm X).2 a) = ((rootDepth v d a : ℝ) : WithTop ℝ)

theorem Reduced.active (hh : C.ValuationShift v h) (hc : ν c = ((d : ℝ) : WithTop ℝ))
    {X : Additive (lieKernel C.G K)} {Z : Residues R k} (hz : Reduced C h c X Z) (b : Option R) :
    Active Z b ↔ ExactAt C v d X b := by
  obtain ⟨⟨H, z⟩, rfl⟩ := C.expand.surjective X
  unfold Reduced at hz
  rw [C.adjoint_point_expand, map_smul, LinearEquiv.symm_apply_apply] at hz
  cases b with
  | none =>
    simp only [Active, ExactAt, LinearEquiv.symm_apply_apply]
    have he (χ : D.X) : Z.1 χ ≠ 0 ↔ ν (H χ) = ((d : ℝ) : WithTop ℝ) :=
      reduces_nonzero hc (hz.1 χ)
    simp only [ne_eq, LinearMap.ext_iff, LinearMap.zero_apply, not_forall]
    exact exists_congr he
  | some a =>
    simp only [Active, ExactAt, LinearEquiv.symm_apply_apply]
    let y : K := Lie.characterValue (C.L.weight (D.datum.root a)) h
    change Z.2 a ≠ 0 ↔ ν (z a) = _
    rw [reduces_nonzero (y := y * z a) hc (hz.2 a), AddValuation.map_mul, show
      ν y = ((v (D.datum.root a) : ℝ) : WithTop ℝ) from hh a, add_comm]
    have he : ((d : ℝ) : WithTop ℝ) = ((rootDepth v d a : ℝ) : WithTop ℝ) +
        ((v (D.datum.root a) : ℝ) : WithTop ℝ) := by
      rw [← WithTop.coe_add, rootDepth, Rat.cast_sub, sub_add_cancel]
    rw [he, le_antisymm_iff, le_antisymm_iff,
      WithTop.add_le_add_iff_right WithTop.coe_ne_top,
      WithTop.add_le_add_iff_right WithTop.coe_ne_top]

private theorem graded_nonzero {q : ℚ} (z : P.graded.piece q) :
    P.graded.reduce q z ≠ 0 ↔ ν z.val.val = ((q : ℝ) : WithTop ℝ) := by
  rw [ne_eq, P.graded.ker_reduce, not_lt, ← P.val_eq]
  have h := (P.graded.mem_piece q _).mp z.property
  exact ⟨fun h' => by rw [le_antisymm h' h, WithTop.map_coe],
    fun h' => (WithTop.map_injective (Rat.cast_injective (α := ℝ))
      (show WithTop.map (fun t : ℚ => (t : ℝ)) (P.graded.val z.val) =
        WithTop.map (fun t : ℚ => (t : ℝ)) (q : WithTop ℚ) from h')).le⟩

theorem leading_active (f : C.Coordinates) (X : f.lattice v d) (b : Option R) :
    Active (f.leading v d X) b ↔ ExactAt C v d (GeometricLie.extend K C.G X.val).val b := by
  rw [← f.spec]
  cases b with
  | none =>
    simp only [Active, ExactAt, LinearEquiv.symm_apply_apply, ne_eq, LinearMap.ext_iff,
      LinearMap.zero_apply, not_forall]
    exact exists_congr fun χ => graded_nonzero (f.toralPiece v d X χ)
  | some a =>
    simp only [Active, ExactAt, LinearEquiv.symm_apply_apply]
    exact graded_nonzero (P := P) (q := rootDepth v d a) ⟨_, X.property.2 a⟩

/-- A single residue operator carries reductions of all scaled vectors. -/
def Represents (C : Chart R P) (h : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp K)
    (g : rationalPoints C.G) (T : Module.End kbar (Residues R k)) : Prop :=
  ∀ (c : K) (X : Additive (lieKernel C.G K)) (Z : Residues R k),
    Reduced C h c X Z → Reduced C h c (C.geometricAdjoint g X) (T Z)

variable {g : rationalPoints C.G} {T : Module.End (AlgebraicClosure k) (Residues R k)}

theorem exists_represents (hh : C.ValuationShift v h) (M : C.OriginModel S) (hg : C.Fixes v g) :
    ∃ u : GeometricLie.Points kbar S.G, Represents C h g (action S u) := by
  obtain ⟨s, hs⟩ := section_exists hh M hg
  let u := M.special (M.model.reduction s)
  let r := M.model.integralPointMap s
  have hi : r ∈ M.model.integralPoints := ⟨s, rfl⟩
  refine ⟨u, fun c X Z hz => ?_⟩
  let Y := c⁻¹ • adjoint C.G K (C.point h) X
  have hY : C.splitBound 0 0 Y := (integral_iff C _).mpr ⟨Z, hz⟩
  have hb := (((M.mem_integralPoints r).mp hi).2 Y).mpr hY
  obtain ⟨W, hW⟩ := (integral_iff C _).mp hb
  have he : W = action S u Z := by
    rw [action_apply, LinearEquiv.eq_symm_apply]
    exact M.adjoint s Y Z W hz hW
  rw [← he]
  unfold Y r at hW
  rw [hs, map_smul, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel_right,
    map_mul, Module.End.mul_apply] at hW
  exact hW

/-- Leading support is exactly the support of the scaled geometric reduction,
although the actual leading coefficients can differ by units. -/
theorem Represents.source (ht : Represents C h g T) (hh : C.ValuationShift v h)
    (hp : PreservesCosets v T) (f : C.Coordinates) (d : ℚ) (X X' : f.lattice v d)
    (he : X'.val = g • X.val) (b : Option R) (hb : Active (f.leading v d X') b) :
    ∃ a, Active (f.leading v d X) a ∧ edge v T a b := by
  obtain ⟨c, hc⟩ := exists_value A d
  obtain ⟨Z, hz⟩ := exists_reduced hh hc ((f.splitBound_iff v d X.val).mpr X.property)
  have hb' := (leading_active f X' b).mp hb
  rw [he, C.extend_smul] at hb'
  obtain ⟨a, ha, hab⟩ := edge_source hp Z b (((ht c _ Z hz).active hh hc b).mpr hb')
  exact ⟨a, (leading_active f X a).mpr ((hz.active hh hc a).mp ha), hab⟩

private theorem tame_of_value {x : K} {q : ℚ} (hx : x ∈ B.tameField)
    (he : ν x = ((q : ℝ) : WithTop ℝ)) : ¬ ringChar k ∣ q.den := by
  have h0 : x ≠ 0 := (ν).ne_top_iff.mp (by rw [he]; exact WithTop.coe_ne_top)
  obtain ⟨s, hs, hv⟩ := PositionDescent.val_tame hx h0
  have hsq : s = q := Rat.cast_injective (WithTop.coe_eq_coe.mp (hv.symm.trans he))
  rwa [← hsq]

private theorem Represents.coset (ht : Represents C h g T) (hh : C.ValuationShift v h)
    (hC : C.Realizes t) (hc : ν c = ((d : ℝ) : WithTop ℝ))
    {H : ToralPoint D K} {z : R → K} (hH : ∀ χ, H χ ∈ B.tameField)
    (hz : ∀ a, z a ∈ B.tameField) {Z : Residues R k}
    (hZ : Reduced C h c (C.expand (H, z)) Z) : Coset (ringChar k) v d (T Z) := by
  let Y := C.geometricAdjoint g (C.expand (H, z))
  have hfix (σ : Gal(K/F)) (hσ : σ ∈ B.tameField.fixingSubgroup) : σ • Y = Y := by
    have hf := (IntermediateField.mem_fixingSubgroup_iff _ _).mp hσ
    have hg : σ • geometricPoint C.G g = geometricPoint C.G g :=
      PositionDescent.smul_rational C.G g σ
    change σ • adjoint C.G K (geometricPoint C.G g) (C.expand (H, z)) =
      adjoint C.G K (geometricPoint C.G g) (C.expand (H, z))
    rw [PositionDescent.smul_adjoint, hg, PositionDescent.smul_expand_of_fix hC σ
      (fun x => hf x.val x.property)]
    exact congrArg _ (congrArg C.expand (Prod.ext (LinearMap.ext fun χ => hf _ (hH χ))
      (funext fun a => hf _ (hz a))))
  obtain ⟨hY, hy⟩ := PositionDescent.coords_mem_of_fixed hC hfix
  intro b hb
  have he : ExactAt C v d Y b := ((ht _ _ _ hZ).active hh hc b).mp hb
  cases b with
  | none =>
    obtain ⟨χ, hχ⟩ := he
    rw [coordShift, sub_zero]
    exact tame_of_value (hY χ) hχ
  | some a => exact tame_of_value (q := rootDepth v d a) (hy a) he

private theorem reduces_zero : B.ReducesTo 0 0 :=
  ⟨(O).zero_mem, map_zero B.integerResidue⟩

private theorem reduces_one : B.ReducesTo 1 1 :=
  ⟨(O).one_mem, map_one B.integerResidue⟩

private theorem reduces_at_zero {x : B.tameField} {y : kbar} (hy : HasLead P 0 x y) :
    B.ReducesTo x.val y := by
  obtain ⟨hx, rfl⟩ := hy
  obtain ⟨hi, he⟩ := P.reduce_eq 0 LiftGrade.tame_zero ⟨x, hx⟩
  have h : B.ReducesTo (x.val / B.power 0 LiftGrade.tame_zero) (P.graded.reduce 0 ⟨x, hx⟩) := by
    refine ⟨hi, ?_⟩
    change B.extensionIntegersResidue (IsLocalRing.residue O _) = _
    rw [he]
    change B.residue ((fixedFieldResidueEquiv F).symm
      (fixedFieldResidueEquiv F (B.residue.symm _))) = _
    rw [RingEquiv.symm_apply_apply, RingEquiv.apply_symm_apply]
  rwa [LiftGrade.power_zero, div_one] at h

/-- Tame lifts of toral vectors and root vectors test all the required columns. -/
theorem Represents.preserves (ht : Represents C h g T) (hh : C.ValuationShift v h)
    (hC : C.Realizes t) : PreservesCosets v T := by
  constructor
  · intro X
    obtain ⟨H, hH⟩ := exists_toral_lift (P := P) 0 X
      (fun hd => (LiftGrade.tame_zero (k := k) hd).elim)
    refine ht.coset hh hC (c := 1) (by simp) (H := B.geometricPoint H) (z := 0)
      (fun χ => (H χ).property) (fun _ => B.tameField.zero_mem) ?_
    unfold Reduced
    rw [inv_one, one_smul, C.adjoint_point_expand, LinearEquiv.symm_apply_apply]
    refine ⟨fun χ => reduces_at_zero (hH χ), fun a => ?_⟩
    simp only [Pi.zero_apply, mul_zero]
    exact reduces_zero
  · intro a
    let z : R → K := Pi.single a 1
    have hz : ∀ j, z j ∈ B.tameField := by
      intro j
      by_cases he : j = a <;> simp [z, he]
    refine ht.coset hh hC (hh a) (H := 0) (fun _ => B.tameField.zero_mem) hz ?_
    unfold Reduced
    rw [C.adjoint_point_expand, map_smul, LinearEquiv.symm_apply_apply]
    constructor
    · intro χ
      simp only [Prod.smul_fst, smul_zero, line, LinearMap.zero_apply]
      exact reduces_zero
    · intro j
      by_cases he : j = a
      · subst j
        simp only [Prod.smul_snd, Pi.smul_apply, smul_eq_mul, line, z, Pi.single_eq_same,
          mul_one, inv_mul_cancel₀ (Lie.characterValue (C.L.weight (D.datum.root a)) h).ne_zero]
        exact reduces_one
      · simp only [Prod.smul_snd, Pi.smul_apply, smul_eq_mul, line, z, Pi.single_eq_of_ne he,
          mul_zero]
        exact reduces_zero

end Langlands.Endoscopy.Weighted.Facet.Wild
