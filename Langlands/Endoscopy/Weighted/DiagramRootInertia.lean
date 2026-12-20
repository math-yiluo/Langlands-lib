import Langlands.Endoscopy.Weighted.DiagramRootProduct
import Langlands.Endoscopy.Weighted.RootResidue
import Langlands.Geometry.Building.TorusFiltration.TameGalois

/-! # Symmetry of a restricted root under inertia -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted
open GroupScheme GroupScheme.GaloisPointComparison Nonstandard CharZeroLocalField
open LocalGalois.Separable Geometry.Building

variable {D D' E A B H G : BasedDatum.{0,0,0}} {T : DiagramTorusMaps D D' E A B}
  {P : DiagramRootTable T} {C : DiagramAmbient P H G}
  {F K : Type} [Field F] [NormedField K] [Algebra F K]
  {S : CommGroupScheme (Spec (CommRingCat.of F))}

namespace DiagramRootChart
variable (R : DiagramRootChart C K S) (i : R.Index)

/-- A splitting-field automorphism carrying the restricted root to its negative. -/
def Reverses (σ : K ≃ₐ[F] K) : Prop := ∀ y,
  diagramRestriction C (R.orbit i).α (R.act σ⁻¹ y) = -diagramRestriction C (R.orbit i).α y

variable {R i} {σ : K ≃ₐ[F] K}

theorem Reverses.character (h : R.Reverses i σ) :
    characterLattice.galoisRepresentation F K S σ (R.character i) = -R.character i := by
  apply R.coord.symm.injective
  rw [DiagramRootChart.character, map_neg, R.coord.symm_apply_apply]
  apply C.character_ext
  intro y
  rw [R.dual, map_neg, LinearMap.neg_apply, (R.orbit i).norm.on_fixed C,
    (R.orbit i).norm.on_fixed C, h y, mul_neg]

theorem Reverses.value (h : R.Reverses i σ) (g : rationalPoints S.toGrp) :
    σ (R.value g i : K) = (R.value g i : K)⁻¹ := by
  change σ (torusValue K S (R.character i) g) = _
  rw [← torusValue_galois, h.character, DiagramRootChart.character, ← map_neg]
  change ((R.point g (-(R.orbit i).χ)).toMul : K) = _
  rw [map_neg, R.value_eq]
  rw [toMul_neg, Units.val_inv_eq_inv_val]

theorem Reverses.inv (h : R.Reverses i σ) : R.Reverses i σ⁻¹ := by
  intro y
  have e := h (R.act σ y)
  rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one] at e
  rw [inv_inv]
  exact neg_eq_iff_eq_neg.mp e.symm

theorem Reverses.square (h : R.Reverses i σ) (x : R.rootField i) : σ (σ (x : K)) = x := by
  apply (R.mem_rootField_iff i x).mp x.property (σ * σ)
  intro y
  rw [mul_inv_rev, map_mul, Module.End.mul_apply, h _, h _, neg_neg]

theorem Reverses.mem (h : R.Reverses i σ) (x : R.rootField i) : σ (x : K) ∈ R.rootField i := by
  apply (R.mem_rootField_iff i _).mpr
  intro τ ht
  have he := (R.mem_rootField_iff i x).mp x.property (σ⁻¹ * τ * σ) (by
    intro y
    rw [mul_inv_rev, mul_inv_rev, map_mul, Module.End.mul_apply, h _, map_mul,
      Module.End.mul_apply, ht, h.inv _, neg_neg])
  apply σ.symm.injective
  rw [AlgEquiv.symm_apply_apply]
  exact he

/-- The sign involution on the field of the root. -/
def Reverses.involution (h : R.Reverses i σ) : Gal((R.rootField i)/F) where
  toFun x := ⟨σ (x : K), h.mem x⟩
  invFun x := ⟨σ (x : K), h.mem x⟩
  left_inv x := Subtype.ext (h.square x)
  right_inv x := Subtype.ext (h.square x)
  map_add' x y := Subtype.ext (map_add σ (x : K) (y : K))
  map_mul' x y := Subtype.ext (map_mul σ (x : K) (y : K))
  commutes' x := Subtype.ext (σ.commutes x)

theorem Reverses.involution_value (h : R.Reverses i σ) (g : rationalPoints S.toGrp) :
    h.involution (R.value g i) = (R.value g i)⁻¹ := Subtype.ext (h.value g)

theorem Reverses.involution_sq (h : R.Reverses i σ) : h.involution ^ 2 = 1 := by
  rw [pow_two]
  exact AlgEquiv.ext fun x => Subtype.ext (h.square x)

/-- The induced automorphism is independent of the chosen reversing element. -/
theorem Reverses.involution_eq (h : R.Reverses i σ) {τ : K ≃ₐ[F] K} (hτ : R.Reverses i τ) :
    h.involution = hτ.involution := by
  apply AlgEquiv.ext
  intro x
  have he := (R.mem_rootField_iff i x).mp x.property (σ⁻¹ * τ) (by
    intro y
    rw [mul_inv_rev, map_mul, Module.End.mul_apply, hτ _, h.inv _, neg_neg])
  apply Subtype.ext
  change σ (x : K) = τ (x : K)
  apply σ.symm.injective
  rw [AlgEquiv.symm_apply_apply]
  exact he.symm

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [Normal F K] [Algebra K (SeparableClosure F)] [IsScalarTower F K (SeparableClosure F)]

/-- The two signs of the restricted root are conjugate already under inertia. -/
def InertiaSymmetric (R : DiagramRootChart C K S) (i : R.Index) : Prop :=
  ∃ σ ∈ separableInertia F, R.Reverses i (σ.restrictNormal K)

theorem inertia_fixed (R : DiagramRootChart C K S) (i : R.Index)
    (σ : Gal(SeparableClosure F/F)) (hσ : σ ∈ separableInertia F)
    {ε : rationalPoints S.toGrp} {n : ℕ} (hn : ¬residueChar F ∣ n) (hε : ε ^ n = 1) :
    σ.restrictNormal K (R.value ε i : K) = (R.value ε i : K) := by
  have hw : R.value ε i ^ n = 1 := by
    change rootFieldCharacter K S (R.character i) ε ^ n = 1
    rw [← map_pow, hε, map_one]
  have he : (R.value ε i : K) ^ n = 1 := by
    change (R.rootField i).val (R.value ε i) ^ n = 1
    rw [← map_pow, hw, map_one]
  apply (algebraMap K (SeparableClosure F)).injective
  rw [AlgEquiv.restrictNormal_commutes]
  apply (mem_inertiaFixedField_iff F _).mp _ σ hσ
  apply mem_inertiaFixedField_of_pow_eq_one_of_isUnit F
    (isUnit_natCast_sepClosureIntegers F hn)
  rw [← map_pow, he, map_one]

theorem InertiaSymmetric.sign (h : R.InertiaSymmetric i) {ε : rationalPoints S.toGrp}
    {n : ℕ} (hn : ¬residueChar F ∣ n) (hε : ε ^ n = 1) :
    R.value ε i = 1 ∨ R.value ε i = -1 := by
  obtain ⟨σ, hσ, hr⟩ := h
  have he := hr.value ε
  rw [R.inertia_fixed i σ hσ hn hε] at he
  rw [← sq_eq_one_iff]
  apply (R.rootField i).val.injective
  rw [map_pow, map_one, pow_two]
  exact (mul_eq_one_iff_inv_eq₀ (show (R.value ε i : K) ≠ 0 from
    (R.point ε (R.orbit i).χ).toMul.ne_zero)).mpr he.symm

end DiagramRootChart
end Langlands.Endoscopy.Weighted
