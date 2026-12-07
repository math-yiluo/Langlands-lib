import Langlands.Covering.BrylinskiDeligne.SplitK2CoverExistence

/-! # Full faithfulness of the incarnation of bisector data

For bisector data `δ₁ = (D₁, η₁)` and `δ₂ = (D₂, η₂)` for the same Weyl-invariant quadratic form
`Q`, every isomorphism `φ` of the incarnated lattice data comes from a unique morphism of bisector
data: the function `ξ(y)` is the coefficient of `φ(y, 1)`. This proves
`IncarnationFullyFaithfulStatement`.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Langlands.GroupScheme Langlands.GroupTheory

attribute [local instance] Langlands.Covering.BrylinskiDeligne.signCoefficientAction

namespace Langlands.Covering.BrylinskiDeligne

namespace LatticeSignExtension

variable (F : Type u) [Field F] {Y : Type*} [AddCommGroup Y] (D : LinearMap.BilinForm ℤ Y)

/-- Multiplying by the central coefficient `a` multiplies the coefficient of a point by `a`. -/
theorem inl_mul_mk (y : Y) (a b : Fˣ) :
    (groupExtension F D).inl a * mk F D y b = mk F D y (a * b) := by
  rw [inl_eq_mk, mk_mul, zero_add, map_zero, LinearMap.zero_apply, zpow_zero, mul_one]

/-- The point `(y, a)` is the product of the central coefficient `a` and the point `(y, 1)`. -/
theorem mk_eq_inl_mul (y : Y) (a : Fˣ) :
    mk F D y a = (groupExtension F D).inl a * mk F D y 1 := by
  rw [inl_mul_mk, mul_one]

end LatticeSignExtension

namespace BisectorDatum

variable {F : Type u} [Field F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    {p : SplitPinning G} {Q : WeylInvariantQuadraticForm p} {δ₁ δ₂ : BisectorDatum p Q}

namespace Hom

/-- A morphism of bisector data is determined by its incarnation: the coefficient of the image
of `(y, 1)` is `ξ(y)`. -/
theorem incarnation_injective :
    Function.Injective fun ξ : Hom δ₁ δ₂ => ξ.incarnation := by
  intro ξ ξ' h
  apply Hom.ext
  funext y
  have h' : (ξ.incarnation.equiv (LatticeSignExtension.mk F δ₁.bisector.form y 1)).left =
      (ξ'.incarnation.equiv (LatticeSignExtension.mk F δ₁.bisector.form y 1)).left := by
    rw [show ξ.incarnation = ξ'.incarnation from h]
  rwa [incarnation_equiv_mk, incarnation_equiv_mk, LatticeSignExtension.mk_left,
    LatticeSignExtension.mk_left, one_mul, one_mul] at h'

/-- The function `Y → Fˣ` of an isomorphism `φ` of incarnations: `ξ_φ(y)` is the coefficient of
`φ(y, 1)`. -/
def ofIncarnationFun (φ : LatticeDatum.Iso δ₁.incarnation δ₂.incarnation)
    (y : cocharacterLattice p.torus) : Fˣ :=
  (φ.equiv (LatticeSignExtension.mk F δ₁.bisector.form y 1)).left

/-- An isomorphism of incarnations preserves the lattice coordinate, so it sends `(y, 1)` to
`(y, ξ_φ(y))`. -/
theorem iso_equiv_mk_one (φ : LatticeDatum.Iso δ₁.incarnation δ₂.incarnation)
    (y : cocharacterLattice p.torus) :
    φ.equiv (LatticeSignExtension.mk F δ₁.bisector.form y 1) =
      LatticeSignExtension.mk F δ₂.bisector.form y (ofIncarnationFun φ y) := by
  have hr : (φ.equiv (LatticeSignExtension.mk F δ₁.bisector.form y 1)).right =
      Multiplicative.ofAdd y :=
    φ.equiv.rightHom_map _
  calc φ.equiv (LatticeSignExtension.mk F δ₁.bisector.form y 1)
      = LatticeSignExtension.mk F δ₂.bisector.form
          (φ.equiv (LatticeSignExtension.mk F δ₁.bisector.form y 1)).right.toAdd
          (φ.equiv (LatticeSignExtension.mk F δ₁.bisector.form y 1)).left :=
        (LatticeSignExtension.mk_right_left F δ₂.bisector.form _).symm
    _ = LatticeSignExtension.mk F δ₂.bisector.form y (ofIncarnationFun φ y) := by
        rw [hr, toAdd_ofAdd]
        rfl

/-- An isomorphism of incarnations sends `(y, a)` to `(y, a ξ_φ(y))`. -/
theorem iso_equiv_mk (φ : LatticeDatum.Iso δ₁.incarnation δ₂.incarnation)
    (y : cocharacterLattice p.torus) (a : Fˣ) :
    φ.equiv (LatticeSignExtension.mk F δ₁.bisector.form y a) =
      LatticeSignExtension.mk F δ₂.bisector.form y (a * ofIncarnationFun φ y) := by
  have hinl : φ.equiv ((LatticeSignExtension.groupExtension F δ₁.bisector.form).inl a) =
      (LatticeSignExtension.groupExtension F δ₂.bisector.form).inl a :=
    φ.equiv.map_inl a
  rw [LatticeSignExtension.mk_eq_inl_mul F δ₁.bisector.form y a, map_mul, hinl,
    iso_equiv_mk_one, LatticeSignExtension.inl_mul_mk]

/-- The sign `(-1) ^ (n₁ - n₂)` is the quotient `(-1) ^ n₂ / (-1) ^ n₁`. -/
private theorem negOne_zpow_sub (n₁ n₂ : ℤ) :
    (-1 : Fˣ) ^ (n₁ - n₂) = (-1 : Fˣ) ^ n₂ * ((-1 : Fˣ) ^ n₁)⁻¹ := by
  rw [← zpow_neg, ← zpow_add,
    show n₁ - n₂ = n₂ + -n₁ + 2 * (n₁ - n₂) by ring, zpow_add,
    negOne_zpow_even F (even_two_mul _), mul_one]

/-- The defect of additivity of `ξ_φ` is the sign of the difference of the bisectors, by
comparing the coefficients of `φ((y₁, 1) (y₂, 1)) = φ(y₁, 1) φ(y₂, 1)`. -/
theorem ofIncarnationFun_map_add (φ : LatticeDatum.Iso δ₁.incarnation δ₂.incarnation)
    (y₁ y₂ : cocharacterLattice p.torus) :
    ofIncarnationFun φ (y₁ + y₂) * (ofIncarnationFun φ y₁)⁻¹ * (ofIncarnationFun φ y₂)⁻¹ =
      (-1 : Fˣ) ^ (δ₁.bisector.form y₁ y₂ - δ₂.bisector.form y₁ y₂) := by
  have h := map_mul φ.equiv (LatticeSignExtension.mk F δ₁.bisector.form y₁ 1)
    (LatticeSignExtension.mk F δ₁.bisector.form y₂ 1)
  rw [LatticeSignExtension.mk_mul, iso_equiv_mk φ (y₁ + y₂), iso_equiv_mk_one φ y₁,
    iso_equiv_mk_one φ y₂, LatticeSignExtension.mk_mul] at h
  have hl := congrArg NormalizedTwoCocycle.Extension.left h
  simp only [LatticeSignExtension.mk_left, one_mul] at hl
  rw [negOne_zpow_sub]
  generalize ofIncarnationFun φ (y₁ + y₂) = c at hl ⊢
  generalize ofIncarnationFun φ y₁ = a at hl ⊢
  generalize ofIncarnationFun φ y₂ = b at hl ⊢
  generalize (-1 : Fˣ) ^ δ₁.bisector.form y₁ y₂ = s₁ at hl ⊢
  generalize (-1 : Fˣ) ^ δ₂.bisector.form y₁ y₂ = s₂ at hl ⊢
  rw [eq_inv_mul_iff_mul_eq.mpr hl]
  calc s₁⁻¹ * (a * b * s₂) * a⁻¹ * b⁻¹ = s₂ * s₁⁻¹ * (a * a⁻¹) * (b * b⁻¹) := by ac_rfl
    _ = s₂ * s₁⁻¹ := by rw [mul_inv_cancel, mul_inv_cancel, mul_one, mul_one]

/-- At a simple coroot `α^∨`, `ξ_φ(α^∨) = η₂(α^∨) / η₁(α^∨)`, from the compatibility of `φ`
with the comparisons at the distinguished lift of `α^∨`. -/
theorem ofIncarnationFun_simpleCoroot (φ : LatticeDatum.Iso δ₁.incarnation δ₂.incarnation)
    (i : p.base.support) :
    ofIncarnationFun φ (corootLatticeInclusion p (simpleCorootBasis p i)) =
      δ₂.eta (Multiplicative.ofAdd (simpleCorootBasis p i)) /
        δ₁.eta (Multiplicative.ofAdd (simpleCorootBasis p i)) := by
  have h₁ := incarnation_comparison_simpleCorootLift δ₁ i
  have h₂ := incarnation_comparison_simpleCorootLift δ₂ i
  have hc := congrArg
    (fun z : Pullback δ₂.incarnation.extension.rightHom (corootLatticeHom p) =>
      (z : δ₂.Carrier × Multiplicative (CorootLattice p)).1)
    (φ.comparison_comm (simpleCorootLift p (corootPolarization p Q.form) i))
  simp only [pullbackExtensionCongr_apply_coe, h₁, h₂] at hc
  rw [iso_equiv_mk] at hc
  have hl := congrArg NormalizedTwoCocycle.Extension.left hc
  rw [LatticeSignExtension.mk_left, LatticeSignExtension.mk_left] at hl
  rw [eq_div_iff_mul_eq', mul_comm, hl]

/-- The morphism of bisector data defined by an isomorphism of the incarnations. -/
def ofIncarnation (φ : LatticeDatum.Iso δ₁.incarnation δ₂.incarnation) : Hom δ₁ δ₂ where
  toFun := ofIncarnationFun φ
  map_add := ofIncarnationFun_map_add φ
  map_simpleCoroot := ofIncarnationFun_simpleCoroot φ

@[simp] theorem ofIncarnation_toFun (φ : LatticeDatum.Iso δ₁.incarnation δ₂.incarnation)
    (y : cocharacterLattice p.torus) :
    (ofIncarnation φ).toFun y = ofIncarnationFun φ y :=
  rfl

/-- Every isomorphism of incarnations is the incarnation of a morphism of bisector data. -/
theorem incarnation_ofIncarnation (φ : LatticeDatum.Iso δ₁.incarnation δ₂.incarnation) :
    (ofIncarnation φ).incarnation = φ :=
  LatticeDatum.Iso.ext fun x => by
    obtain ⟨y, a, rfl⟩ : ∃ y a, x = LatticeSignExtension.mk F δ₁.bisector.form y a :=
      ⟨x.right.toAdd, x.left, rfl⟩
    rw [incarnation_equiv_mk, iso_equiv_mk, ofIncarnation_toFun]

/-- The incarnation, a bijection from the morphisms of bisector data `δ₁ ⟶ δ₂` to the
isomorphisms of the incarnated lattice data, with inverse `ofIncarnation`. -/
def incarnationEquiv : Hom δ₁ δ₂ ≃ LatticeDatum.Iso δ₁.incarnation δ₂.incarnation where
  toFun ξ := ξ.incarnation
  invFun := ofIncarnation
  left_inv ξ := incarnation_injective (incarnation_ofIncarnation ξ.incarnation)
  right_inv := incarnation_ofIncarnation

end Hom

end BisectorDatum

/-- **Full faithfulness of the incarnation.** For bisector data `δ₁, δ₂` for the same
Weyl-invariant quadratic form, `ξ ↦ ξ.incarnation` is a bijection from the morphisms of bisector
data `δ₁ ⟶ δ₂` to the isomorphisms of the incarnated lattice data. -/
theorem incarnationFullyFaithful : IncarnationFullyFaithfulStatement.{u} := by
  intro F _ G _ p Q δ₁ δ₂
  exact ⟨BisectorDatum.Hom.incarnation_injective,
    fun φ => ⟨BisectorDatum.Hom.ofIncarnation φ, BisectorDatum.Hom.incarnation_ofIncarnation φ⟩⟩

end Langlands.Covering.BrylinskiDeligne
