import Langlands.Stabilization.Coefficient.CentreModelTau
import Langlands.Stabilization.Elliptic.DualModelCentreProof
import Langlands.Stabilization.Elliptic.GaloisTriple
import Langlands.Stabilization.Elliptic.GaloisCoefficient
import Langlands.Stabilization.Elliptic.RegularInnerForm
import Langlands.GroupScheme.AlgebraicFundamentalGroupStructureProof
import Mathlib.Algebra.Module.CharacterModule
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-! # Centre models from dual torus embeddings -/

noncomputable section

namespace Langlands.Stabilization.Elliptic.GaloisTransfer

open _root_.AlgebraicGeometry GroupScheme GroupScheme.AlgebraicFundamentalGroup
open Endoscopy.Generic Endoscopy.Parameter Coefficient Multiplicative

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

section Characters

/-- The additive character `q ↦ exp(2πiq)` of `ℚ` with values in `ℂˣ`. -/
def ratExp : ℚ →+ Additive ℂˣ :=
  (MonoidHom.toAdditive Circle.toUnits).comp (Circle.expHom.comp
    ((AddMonoidHom.mulLeft (2 * Real.pi)).comp (Rat.castHom ℝ).toAddMonoidHom))

theorem ratExp_apply (q : ℚ) :
    Additive.toMul (ratExp q) = Circle.toUnits (Circle.exp (2 * Real.pi * q)) := rfl

theorem ratExp_eq_zero_iff (q : ℚ) : ratExp q = 0 ↔ ∃ k : ℤ, q = k := by
  constructor
  · intro h
    have h1 : Circle.toUnits (Circle.exp (2 * Real.pi * q)) = 1 := by
      rw [← ratExp_apply, h]
      rfl
    have h2 : Circle.exp (2 * Real.pi * q) = 1 := by
      apply Circle.ext
      have := congrArg Units.val h1
      simpa using this
    obtain ⟨k, hk⟩ := Circle.exp_eq_one.mp h2
    refine ⟨k, ?_⟩
    have hπ : (2 * Real.pi) ≠ 0 := by positivity
    have : (q : ℝ) = (k : ℝ) := mul_left_cancel₀ hπ (hk.trans (mul_comm _ _))
    exact_mod_cast this
  · rintro ⟨k, rfl⟩
    apply Additive.toMul.injective
    rw [ratExp_apply, Rat.cast_intCast, Circle.exp_two_pi_mul_int, map_one]
    rfl

/-- The injective character `ℚ/ℤ → ℂˣ` induced by `ratExp`. -/
def circleChar : AddCircle (1 : ℚ) →+ Additive ℂˣ :=
  QuotientAddGroup.lift _ ratExp (by
    intro q hq
    obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hq
    rw [AddMonoidHom.mem_ker, ratExp_eq_zero_iff]
    exact ⟨k, by simp⟩)

theorem circleChar_injective : Function.Injective circleChar := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨q, rfl⟩ := QuotientAddGroup.mk_surjective x
  change ratExp q = 0 at hx
  obtain ⟨k, rfl⟩ := (ratExp_eq_zero_iff q).mp hx
  rw [QuotientAddGroup.eq_zero_iff]
  exact AddSubgroup.mem_zmultiples_iff.mpr ⟨k, by simp⟩

end Characters

variable {F : Type} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}

section Embedding

variable (a : Choice F G) {n : ℕ} (j : TorusDualPoints a →* ComplexGL n)

/-- A faithful dual torus embedding that is diagonal in some basis has the weights of that
basis spanning the cocharacter lattice. -/
theorem span_eq_top (hj : Function.Injective j) {q : ComplexGL n}
    {w : Fin n → a.lattice (AlgebraicClosure F)}
    (hw : ∀ z, (q * j z * q⁻¹).val = Matrix.diagonal fun i => (z (ofAdd (w i)) : ℂ)) :
    Submodule.span ℤ (Set.range w) = ⊤ := by
  rw [Submodule.eq_top_iff']
  intro ν
  by_contra hν
  set S := Submodule.span ℤ (Set.range w)
  have hne : S.mkQ ν ≠ 0 := by
    rwa [Ne, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  obtain ⟨c, hc⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero hne
  let f : a.lattice (AlgebraicClosure F) →+ Additive ℂˣ :=
    circleChar.comp (AddMonoidHom.comp c S.mkQ.toAddMonoidHom)
  let z : TorusDualPoints a := AddMonoidHom.toMultiplicativeLeft f
  have hzw : ∀ i, (z (ofAdd (w i)) : ℂ) = 1 := by
    intro i
    have hm : S.mkQ (w i) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.subset_span ⟨i, rfl⟩)
    change ((Additive.toMul (circleChar (c (S.mkQ (w i)))) : ℂˣ) : ℂ) = 1
    rw [hm, map_zero, map_zero]
    rfl
  have h1 : q * j z * q⁻¹ = 1 := by
    apply Units.ext
    rw [hw, Units.val_one]
    simp only [hzw]
    exact Matrix.diagonal_one
  have hz : z = 1 := by
    apply hj
    rw [map_one]
    calc j z = q⁻¹ * (q * j z * q⁻¹) * q := by group
      _ = 1 := by rw [h1]; group
  have h0 : c (S.mkQ ν) = 0 := by
    apply circleChar_injective
    rw [map_zero]
    have h2 : z (ofAdd ν) = 1 := by rw [hz]; rfl
    change Additive.ofMul (z (ofAdd ν)) = 0
    rw [h2]
    rfl
  exact hc h0

/-- The cocharacters `ν` for which `z ↦ z(ν)` on the dual torus is the restriction of a
continuous function of the matrix `j z`. -/
def coordinateSubgroup : AddSubgroup (a.lattice (AlgebraicClosure F)) where
  carrier := {ν | ∃ f : ComplexGL n → ℂ, Continuous f ∧ ∀ z, f (j z) = (z (ofAdd ν) : ℂ)}
  zero_mem' := ⟨fun _ => 1, continuous_const, fun z => by simp⟩
  add_mem' := by
    rintro ν μ ⟨f, hf, hfz⟩ ⟨g, hg, hgz⟩
    refine ⟨fun x => f x * g x, hf.mul hg, fun z => ?_⟩
    simp only [hfz, hgz, ofAdd_add, map_mul, Units.val_mul]
  neg_mem' := by
    rintro ν ⟨f, hf, hfz⟩
    refine ⟨fun x => f x⁻¹, hf.comp continuous_inv, fun z => ?_⟩
    change f (j z)⁻¹ = _
    rw [← map_inv j z, hfz, MonoidHom.inv_apply, ofAdd_neg, map_inv]

theorem mem_coordinateSubgroup {q : ComplexGL n} {w : Fin n → a.lattice (AlgebraicClosure F)}
    (hw : ∀ z, (q * j z * q⁻¹).val = Matrix.diagonal fun i => (z (ofAdd (w i)) : ℂ))
    (i : Fin n) : w i ∈ coordinateSubgroup a j := by
  refine ⟨fun x => (q * x * q⁻¹).val i i, ?_, fun z => ?_⟩
  · exact (Units.continuous_val.comp
      ((continuous_const.mul continuous_id).mul continuous_const)).matrix_elem i i
  · change (q * j z * q⁻¹).val i i = _
    rw [hw, Matrix.diagonal_apply_eq]

theorem coordinateSubgroup_eq_top (hj : Function.Injective j) {q : ComplexGL n}
    {w : Fin n → a.lattice (AlgebraicClosure F)}
    (hw : ∀ z, (q * j z * q⁻¹).val = Matrix.diagonal fun i => (z (ofAdd (w i)) : ℂ)) :
    coordinateSubgroup a j = ⊤ := by
  have hc : AddSubgroup.closure (Set.range w) ≤ coordinateSubgroup a j :=
    (AddSubgroup.closure_le _).mpr (by
      rintro _ ⟨i, rfl⟩
      exact mem_coordinateSubgroup a j hw i)
  rw [← Submodule.span_int_eq_addSubgroupClosure, span_eq_top a j hj hw] at hc
  exact eq_top_iff.mpr hc

/-- The dual torus point attached to a character of `X_*(T)/X_*(T_sc)`. -/
def liftChar :
    (Multiplicative (a.atChoice (AlgebraicClosure F)) →* ℂˣ) →* TorusDualPoints a where
  toFun κ := κ.comp (a.projection (AlgebraicClosure F)).toAddMonoidHom.toMultiplicative
  map_one' := rfl
  map_mul' _ _ := rfl

theorem liftChar_apply (κ : Multiplicative (a.atChoice (AlgebraicClosure F)) →* ℂˣ)
    (ν : a.lattice (AlgebraicClosure F)) :
    liftChar a κ (ofAdd ν) = κ (ofAdd (a.projection (AlgebraicClosure F) ν)) := rfl

theorem toScDual_liftChar (κ : Multiplicative (a.atChoice (AlgebraicClosure F)) →* ℂˣ) :
    toScDual a (liftChar a κ) = 1 := by
  refine MonoidHom.ext fun y => ?_
  have h0 : a.projection (AlgebraicClosure F) (a.corootMap (AlgebraicClosure F) y.toAdd) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr (LinearMap.mem_range_self _ _)
  change κ (ofAdd (a.projection (AlgebraicClosure F)
    (a.corootMap (AlgebraicClosure F) y.toAdd))) = 1
  rw [h0]
  exact map_one κ

theorem exists_liftChar {z : TorusDualPoints a} (hz : toScDual a z = 1) :
    ∃ κ, liftChar a κ = z := by
  let f : a.lattice (AlgebraicClosure F) →ₗ[ℤ] Additive ℂˣ :=
    (MonoidHom.toAdditiveRight z).toIntLinearMap
  have hf : a.corootImage (AlgebraicClosure F) ≤ LinearMap.ker f := by
    intro x hx
    obtain ⟨y, rfl⟩ := LinearMap.mem_range.mp hx
    rw [LinearMap.mem_ker]
    have h1 : z (ofAdd (a.corootMap (AlgebraicClosure F) y)) = 1 :=
      DFunLike.congr_fun hz (ofAdd y)
    change Additive.ofMul (z (ofAdd (a.corootMap (AlgebraicClosure F) y))) = 0
    rw [h1]
    rfl
  refine ⟨AddMonoidHom.toMultiplicativeLeft
    ((a.corootImage (AlgebraicClosure F)).liftQ f hf).toAddMonoidHom, ?_⟩
  exact MonoidHom.ext fun x => rfl

theorem liftChar_injective : Function.Injective (liftChar a) := by
  intro κ κ' h
  refine MonoidHom.ext fun m => ?_
  obtain ⟨ν, hν⟩ := (a.corootImage (AlgebraicClosure F)).mkQ_surjective m.toAdd
  rw [← ofAdd_toAdd m, ← hν]
  exact DFunLike.congr_fun h (ofAdd ν)

variable {a j}

/-- Characters of `X_*(T)/X_*(T_sc)` as points of a subgroup `Z` consisting exactly of the
dual torus points trivial on `X_*(T_sc)`. -/
def centreOfChar (Z : Subgroup (ComplexGL n))
    (hZ : ∀ x, x ∈ Z ↔ ∃ z, toScDual a z = 1 ∧ j z = x) :
    (Multiplicative (a.atChoice (AlgebraicClosure F)) →* ℂˣ) →* Z where
  toFun κ := ⟨j (liftChar a κ), (hZ _).mpr ⟨_, toScDual_liftChar a κ, rfl⟩⟩
  map_one' := Subtype.ext (by simp)
  map_mul' κ κ' := Subtype.ext (by simp)

theorem centreOfChar_bijective (hj : Function.Injective j) (Z : Subgroup (ComplexGL n))
    (hZ : ∀ x, x ∈ Z ↔ ∃ z, toScDual a z = 1 ∧ j z = x) :
    Function.Bijective (centreOfChar Z hZ) := by
  refine ⟨fun κ κ' h => liftChar_injective a (hj (congrArg Subtype.val h)), fun x => ?_⟩
  obtain ⟨z, hz, hzx⟩ := (hZ x.val).mp x.property
  obtain ⟨κ, rfl⟩ := exists_liftChar a hz
  exact ⟨κ, Subtype.ext hzx⟩

/-- The evaluation coordinates of `Z`. -/
def centreEval (hj : Function.Injective j) (Z : Subgroup (ComplexGL n))
    (hZ : ∀ x, x ∈ Z ↔ ∃ z, toScDual a z = 1 ∧ j z = x) :
    Z ≃* (Multiplicative (a.atChoice (AlgebraicClosure F)) →* ℂˣ) :=
  (MulEquiv.ofBijective (centreOfChar Z hZ) (centreOfChar_bijective hj Z hZ)).symm

theorem centreEval_projection (hj : Function.Injective j) (Z : Subgroup (ComplexGL n))
    (hZ : ∀ x, x ∈ Z ↔ ∃ z, toScDual a z = 1 ∧ j z = x) (x : Z) {z : TorusDualPoints a}
    (hz : j z = x.val) (ν : a.lattice (AlgebraicClosure F)) :
    centreEval hj Z hZ x (ofAdd (a.projection (AlgebraicClosure F) ν)) = z (ofAdd ν) := by
  have h : centreOfChar Z hZ (centreEval hj Z hZ x) = x :=
    (MulEquiv.ofBijective (centreOfChar Z hZ) (centreOfChar_bijective hj Z hZ)).apply_symm_apply x
  have h1 : j (liftChar a (centreEval hj Z hZ x)) = x.val := congrArg Subtype.val h
  have h2 : liftChar a (centreEval hj Z hZ x) = z := hj (h1.trans hz.symm)
  rw [← h2]
  rfl

/-- A diagonal matrix with invertible entries. -/
def diagUnit (d : Fin n → ℂˣ) : ComplexGL n where
  val := Matrix.diagonal fun i => (d i : ℂ)
  inv := Matrix.diagonal fun i => ((d i)⁻¹ : ℂˣ)
  val_inv := by simp [Matrix.diagonal_mul_diagonal]
  inv_val := by simp [Matrix.diagonal_mul_diagonal]

theorem continuous_diagUnit : Continuous (diagUnit (n := n)) := by
  rw [Units.continuous_iff]
  constructor
  · change Continuous fun d : Fin n → ℂˣ => Matrix.diagonal fun i => ((d i : ℂˣ) : ℂ)
    exact (continuous_pi fun i => Units.continuous_val.comp (continuous_apply i)).matrix_diagonal
  · change Continuous fun d : Fin n → ℂˣ => Matrix.diagonal fun i => (((d i)⁻¹ : ℂˣ) : ℂ)
    exact (continuous_pi fun i =>
      Units.continuous_coe_inv.comp (continuous_apply i)).matrix_diagonal

theorem isInducing_centreEval (hj : Function.Injective j)
    (hdiag : ∃ (q : ComplexGL n) (w : Fin n → a.lattice (AlgebraicClosure F)),
      ∀ z, (q * j z * q⁻¹).val = Matrix.diagonal fun i => (z (ofAdd (w i)) : ℂ))
    (Z : Subgroup (ComplexGL n)) (hZ : ∀ x, x ∈ Z ↔ ∃ z, toScDual a z = 1 ∧ j z = x) :
    Topology.IsInducing fun x : Z => fun m : a.atChoice (AlgebraicClosure F) =>
      centreEval hj Z hZ x (ofAdd m) := by
  obtain ⟨q, w, hw⟩ := hdiag
  have htop := coordinateSubgroup_eq_top a j hj hw
  have hcont : Continuous fun x : Z => fun m : a.atChoice (AlgebraicClosure F) =>
      centreEval hj Z hZ x (ofAdd m) := by
    refine continuous_pi fun m => ?_
    obtain ⟨ν, rfl⟩ : ∃ ν, a.projection (AlgebraicClosure F) ν = m :=
      (a.corootImage (AlgebraicClosure F)).mkQ_surjective m
    have hν : ν ∈ coordinateSubgroup a j := htop ▸ AddSubgroup.mem_top ν
    have hν' : -ν ∈ coordinateSubgroup a j := htop ▸ AddSubgroup.mem_top (-ν)
    obtain ⟨f, hf, hfz⟩ := hν
    obtain ⟨f', hf', hfz'⟩ := hν'
    rw [Units.continuous_iff]
    constructor
    · convert hf.comp continuous_subtype_val using 1
      funext x
      obtain ⟨z, -, hzx⟩ := (hZ x.val).mp x.property
      simp only [Function.comp_apply]
      rw [centreEval_projection hj Z hZ x hzx, ← hzx, hfz]
    · convert hf'.comp continuous_subtype_val using 1
      funext x
      obtain ⟨z, -, hzx⟩ := (hZ x.val).mp x.property
      simp only [Function.comp_apply]
      rw [centreEval_projection hj Z hZ x hzx, ← hzx, hfz', ofAdd_neg, map_inv]
  let g : (a.atChoice (AlgebraicClosure F) → ℂˣ) → ComplexGL n :=
    fun φ => q⁻¹ * diagUnit (fun i => φ (a.projection (AlgebraicClosure F) (w i))) * q
  have hφ : Continuous fun φ : a.atChoice (AlgebraicClosure F) → ℂˣ =>
      fun i : Fin n => φ (a.projection (AlgebraicClosure F) (w i)) :=
    continuous_pi fun i => continuous_apply _
  have hg : Continuous g :=
    (continuous_const.mul (continuous_diagUnit.comp hφ)).mul continuous_const
  have hgE : (g ∘ fun x : Z => fun m : a.atChoice (AlgebraicClosure F) =>
      centreEval hj Z hZ x (ofAdd m)) = Subtype.val := by
    funext x
    obtain ⟨z, -, hzx⟩ := (hZ x.val).mp x.property
    have hd : diagUnit (fun i => centreEval hj Z hZ x
        (ofAdd (a.projection (AlgebraicClosure F) (w i)))) = q * j z * q⁻¹ := by
      apply Units.ext
      rw [hw]
      change (Matrix.diagonal fun i => ((centreEval hj Z hZ x
        (ofAdd (a.projection (AlgebraicClosure F) (w i))) : ℂˣ) : ℂ)) = _
      simp only [centreEval_projection hj Z hZ x hzx]
    change q⁻¹ * diagUnit _ * q = x.val
    rw [hd, ← hzx]
    group
  exact Topology.IsInducing.of_comp hcont hg (hgE ▸ Topology.IsInducing.subtypeVal)

variable (a)

theorem toScDual_comp_torusAction {z : TorusDualPoints a} (hz : toScDual a z = 1)
    (σ : Gal(AlgebraicClosure F/F)) :
    toScDual a (z.comp (torusAction a σ).toAddMonoidHom.toMultiplicative) = 1 := by
  refine MonoidHom.ext fun y => ?_
  change z (ofAdd (torusAction a σ (a.corootMap (AlgebraicClosure F) y.toAdd))) = 1
  rw [a.corootMap_galois]
  exact DFunLike.congr_fun hz (ofAdd _)

variable [NumberField F]

/-- The centre model of a subgroup `Z` attached to a faithful dual torus embedding `j`, when
`Z` consists exactly of the dual torus points trivial on `X_*(T_sc)` and conjugation by
every element of `B` acts on them through the Galois action on cocharacters. The character
module is `X_*(T)/X_*(T_sc)` with the Galois action `centreAction a`. -/
def dualCentreModel (hj : Function.Injective j)
    (hdiag : ∃ (q : ComplexGL n) (w : Fin n → a.lattice (AlgebraicClosure F)),
      ∀ z, (q * j z * q⁻¹).val = Matrix.diagonal fun i => (z (ofAdd (w i)) : ℂ))
    (Z : Subgroup (ComplexGL n)) (hZ : ∀ x, x ∈ Z ↔ ∃ z, toScDual a z = 1 ∧ j z = x)
    (B : Subgroup (ComplexGL n × Gal(AlgebraicClosure F/F)))
    (hB : ∀ b ∈ B, ∀ z, toScDual a z = 1 → b.1 * j z * b.1⁻¹ =
      j (z.comp (torusAction a b.2⁻¹).toAddMonoidHom.toMultiplicative)) :
    CentreModel (MonoidHom.id Gal(AlgebraicClosure F/F)) B Z where
  M := a.atChoice (AlgebraicClosure F)
  fg := a.atChoice_finite _
  ρ := centreAction a
  smooth := centreAction_open a
  eval := centreEval hj Z hZ
  inducing := isInducing_centreEval hj hdiag Z hZ
  action b hb x := by
    obtain ⟨z, hz, hzx⟩ := (hZ x.val).mp x.property
    let z₁ := z.comp (torusAction a b.2⁻¹).toAddMonoidHom.toMultiplicative
    have hz₁ : toScDual a z₁ = 1 := toScDual_comp_torusAction a hz _
    let y : Z := ⟨j z₁, (hZ _).mpr ⟨z₁, hz₁, rfl⟩⟩
    refine ⟨y, ?_, fun m => ?_⟩
    · change j z₁ = b.1 * x.val * b.1⁻¹
      rw [← hzx, hB b hb z hz]
    · obtain ⟨ν, rfl⟩ : ∃ ν, a.projection (AlgebraicClosure F) ν = m :=
        (a.corootImage (AlgebraicClosure F)).mkQ_surjective m
      change centreEval hj Z hZ y (ofAdd (a.projection (AlgebraicClosure F)
          (torusAction a b.2 ν))) =
        centreEval hj Z hZ x (ofAdd (a.projection (AlgebraicClosure F) ν))
      rw [centreEval_projection hj Z hZ y (z := z₁) rfl,
        centreEval_projection hj Z hZ x hzx]
      change z (ofAdd (torusAction a b.2⁻¹ (torusAction a b.2 ν))) = z (ofAdd ν)
      rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]

theorem dualCentreModel_tau (hj : Function.Injective j)
    (hdiag : ∃ (q : ComplexGL n) (w : Fin n → a.lattice (AlgebraicClosure F)),
      ∀ z, (q * j z * q⁻¹).val = Matrix.diagonal fun i => (z (ofAdd (w i)) : ℂ))
    (Z : Subgroup (ComplexGL n)) (hZ : ∀ x, x ∈ Z ↔ ∃ z, toScDual a z = 1 ∧ j z = x)
    (B : Subgroup (ComplexGL n × Gal(AlgebraicClosure F/F)))
    (hB : ∀ b ∈ B, ∀ z, toScDual a z = 1 → b.1 * j z * b.1⁻¹ =
      j (z.comp (torusAction a b.2⁻¹).toAddMonoidHom.toMultiplicative)) :
    (dualCentreModel a hj hdiag Z hZ B hB).tau = groupTau a := rfl

omit [NumberField F] in
/-- Conjugation by an element of `B` on the points of the centre is conjugation by a lift
`g` over the same Galois element, when the two differ by an element of a subgroup `D`
commuting with those points. -/
theorem conj_eq_of_lift (B : Subgroup (ComplexGL n × Gal(AlgebraicClosure F/F)))
    (D : Subgroup (ComplexGL n))
    (hBD : ∀ b ∈ B, ∀ b' ∈ B, b.2 = b'.2 → b.1⁻¹ * b'.1 ∈ D)
    (hl : ∀ σ, ∃ g, (g, σ) ∈ B ∧ ∀ z, g * j z * g⁻¹ =
      j (z.comp (torusAction a σ⁻¹).toAddMonoidHom.toMultiplicative))
    (hc : ∀ z, toScDual a z = 1 → ∀ h ∈ D, h * j z = j z * h) :
    ∀ b ∈ B, ∀ z, toScDual a z = 1 → b.1 * j z * b.1⁻¹ =
      j (z.comp (torusAction a b.2⁻¹).toAddMonoidHom.toMultiplicative) := by
  intro b hb z hz
  obtain ⟨g, hg, hgj⟩ := hl b.2
  obtain ⟨h, hhd⟩ : ∃ h, g⁻¹ * b.1 = h := ⟨_, rfl⟩
  have hhD : h ∈ D := by
    rw [← hhd]
    exact hBD (g, b.2) hg b hb rfl
  have hb1 : b.1 = g * h := by rw [← hhd, mul_inv_cancel_left]
  calc b.1 * j z * b.1⁻¹ = g * (h * j z) * h⁻¹ * g⁻¹ := by rw [hb1]; group
    _ = g * (j z * h) * h⁻¹ * g⁻¹ := by rw [hc z hz h hhD]
    _ = g * j z * g⁻¹ := by group
    _ = _ := hgj z

end Embedding

variable [NumberField F] {L : MatrixLGroup Gal(AlgebraicClosure F/F)}

omit [NumberField F] in
/-- Two elements of an L-group over the same Galois element differ by an element of the
dual group. -/
theorem inv_mul_mem_dual_of_mem {b b' : ComplexGL L.n × Gal(AlgebraicClosure F/F)}
    (hb : b ∈ L.group) (hb' : b' ∈ L.group) (h : b.2 = b'.2) : b.1⁻¹ * b'.1 ∈ L.dual := by
  have hm := L.group.mul_mem (L.group.inv_mem hb) hb'
  have he : b⁻¹ * b' =
      MonoidHom.inl (ComplexGL L.n) Gal(AlgebraicClosure F/F) (b.1⁻¹ * b'.1) := by
    ext
    · simp
    · simp [h]
  rw [he] at hm
  exact hm

/-- In a dual model, the centre of the L-group consists exactly of the points of any dual
torus that are trivial on `X_*(T_sc)`. -/
theorem mem_center_iff (M : DualModel F G L) (hG : IsConnectedReductive G) (a : Choice F G)
    (x : ComplexGL L.n) :
    x ∈ Endoscopy.Data.center L ↔ ∃ z, toScDual a z = 1 ∧ M.embed a z = x := by
  constructor
  · intro hx
    have hx' := Subgroup.mem_inf.mp hx
    have hr : x ∈ (M.embed a).range := by
      rw [← (M.isDual a).2.2.2.1]
      refine Subgroup.mem_inf.mpr ⟨hx'.1, Subgroup.mem_centralizer_iff.mpr fun h hh => ?_⟩
      exact Subgroup.mem_centralizer_iff.mp hx'.2 h ((M.isDual a).2.1 hh)
    obtain ⟨z, rfl⟩ := hr
    exact ⟨z, (dualModelCentre M hG a z).mp hx, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    exact (dualModelCentre M hG a z).mpr hz

/-- The centre model of `Z(Ĝ)` in `ᴸG` given by the dual torus of a maximal torus `a`. -/
def ambientCentreModel (M : DualModel F G L) (hG : IsConnectedReductive G) (a : Choice F G) :
    CentreModel (MonoidHom.id Gal(AlgebraicClosure F/F)) L.group (Endoscopy.Data.center L) :=
  dualCentreModel a (M.isDual a).1 (M.isDual a).2.2.1 _ (mem_center_iff M hG a) _
    (conj_eq_of_lift a L.group L.dual
      (fun _ hb _ hb' h => inv_mul_mem_dual_of_mem hb hb' h) (M.isDual a).2.2.2.2.2
      (fun z hz h hh => Subgroup.mem_centralizer_iff.mp
        (Subgroup.mem_inf.mp ((mem_center_iff M hG a _).mpr ⟨z, hz, rfl⟩)).2 h hh))

theorem ambientCentreModel_tau (M : DualModel F G L) (hG : IsConnectedReductive G)
    (a : Choice F G) : (ambientCentreModel M hG a).tau = groupTau a := rfl

/-- Every centre model of `Z(Ĝ)` in `ᴸG` has the relative Tamagawa factor of `G`. -/
theorem tau_eq_groupTau_of_dualModel (M : DualModel F G L) (hG : IsConnectedReductive G)
    (a : Choice F G)
    (C : CentreModel (MonoidHom.id Gal(AlgebraicClosure F/F)) L.group
      (Endoscopy.Data.center L)) :
    C.tau = groupTau a := by
  refine (C.tau_eq (ambientCentreModel M hG a) fun σ => ?_).trans
    (ambientCentreModel_tau M hG a)
  obtain ⟨g, hg, -⟩ := (M.isDual a).2.2.2.2.2 σ
  exact ⟨(g, σ), hg, rfl⟩

section Triple

variable (A : GaloisEllipticTriple F L)

theorem tripleCentre_eq : A.D.centre = Endoscopy.Data.center A.galoisL := by
  unfold ExtensionDatum.centre Endoscopy.Data.center
  rw [A.dual_eq]

/-- The centre model of `Z(Ĥ)` in `𝓗` given by the dual torus of a maximal torus `b`
of `H`. -/
def tripleCentreModel (b : Choice F A.H) :
    CentreModel (MonoidHom.id Gal(AlgebraicClosure F/F)) A.D.group A.D.centre :=
  dualCentreModel b (A.model.isDual b).1 (A.model.isDual b).2.2.1 A.D.centre
    (fun x => by
      rw [tripleCentre_eq]
      exact mem_center_iff A.model A.quasiSplit.isConnectedReductive b x)
    A.D.group
    (conj_eq_of_lift b A.D.group A.D.dual
      (fun _ hb _ hb' h => A.D.inv_mul_mem_dual hb hb' h) (A.exists_lift_embed b)
      (fun z hz h hh => by
        have hc : A.model.embed b z ∈ A.D.centre := by
          rw [tripleCentre_eq]
          exact (mem_center_iff A.model A.quasiSplit.isConnectedReductive b _).mpr
            ⟨z, hz, rfl⟩
        exact Subgroup.mem_centralizer_iff.mp (Subgroup.mem_inf.mp hc).2 h hh))

theorem tripleCentreModel_tau (b : Choice F A.H) :
    (tripleCentreModel A b).tau = groupTau b := rfl

/-- Every centre model of `Z(Ĥ)` in `𝓗` has the relative Tamagawa factor of `H`. -/
theorem tripleTau_eq_groupTau (b : Choice F A.H)
    (C : CentreModel (MonoidHom.id Gal(AlgebraicClosure F/F)) A.D.group A.D.centre) :
    C.tau = groupTau b := by
  refine (C.tau_eq (tripleCentreModel A b) fun σ => ?_).trans (tripleCentreModel_tau A b)
  obtain ⟨g, hg⟩ := A.D.onto σ
  exact ⟨(g, σ), hg, rfl⟩

end Triple

/-- For a dual model of a group `G` with L-group `L`, every elliptic triple has coordinates,
and for all coordinates the two relative Tamagawa factors are those of `G` and of `H`. -/
theorem triple_coefficient (M : DualModel F G L) (hG : IsConnectedReductive G) (a : Choice F G)
    (A : GaloisEllipticTriple F L) :
    Nonempty A.D.Coordinates ∧
      ∀ (C : A.D.Coordinates) (b : Choice F A.H),
        C.G.tau = groupTau a ∧ C.H.tau = groupTau b ∧ 0 < groupTau a ∧ 0 < groupTau b ∧
          A.D.value C = groupTau a * (groupTau b)⁻¹ * (Nat.card A.D.Out : ℚ)⁻¹ := by
  obtain ⟨b⟩ := nonempty_choice F A.H A.quasiSplit.isConnectedReductive
  refine ⟨⟨⟨ambientCentreModel M hG a, tripleCentreModel A b⟩⟩, fun C b' => ?_⟩
  have hG' := tau_eq_groupTau_of_dualModel M hG a C.G
  have hH' := tripleTau_eq_groupTau A b' C.H
  refine ⟨hG', hH', tauOne_centreAction_pos a, tauOne_centreAction_pos b', ?_⟩
  unfold ExtensionDatum.value
  rw [hG', hH']

end Langlands.Stabilization.Elliptic.GaloisTransfer
