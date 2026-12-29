import Langlands.Endoscopy.Weighted.WeylGaloisSplitting
import Langlands.Algebra.BrauerComparison.SeparableCohomology
import Langlands.Cohomology.Continuous.InnerConjugationH2Proof

/-! # The continuous Galois class of a locally constant unit cocycle -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.WeylCup
open CategoryTheory groupCohomology BrauerComparison ClassFieldTheory.Local

universe u

section Complex
variable {k : Type u} [CommRing k] [TopologicalSpace k] [IsTopologicalRing k]
  (D : CochainComplex (TopModuleCat.{u} k) ℕ)

private theorem exists_cycle (f : D.X 2) (hf : (D.d 2 3).hom f = 0) :
    ∃ z : D.cycles 2, (D.iCycles 2).hom z = f := by
  let t : TopModuleCat.of k k ⟶ D.X 2 := TopModuleCat.ofHom (ContinuousLinearMap.toSpanSingleton k f)
  have ht : t ≫ D.d 2 3 = 0 := by
    apply ConcreteCategory.hom_ext
    intro r
    change (D.d 2 3).hom (r • f) = 0
    rw [map_smul, hf, smul_zero]
  refine ⟨(D.liftCycles t 3 (by simp) ht).hom 1, ?_⟩
  have h := ConcreteCategory.congr_hom (D.liftCycles_i t 3 (by simp) ht) (1 : k)
  exact h.trans (one_smul k f)

private def classOf (f : D.X 2) (hf : (D.d 2 3).hom f = 0) : D.homology 2 :=
  (D.homologyπ 2).hom (exists_cycle D f hf).choose

private theorem classOf_eq {f g : D.X 2} (hf : (D.d 2 3).hom f = 0)
    (hg : (D.d 2 3).hom g = 0) (s : D.X 1) (hs : (D.d 1 2).hom s = f - g) :
    classOf D f hf = classOf D g hg := by
  have he : (exists_cycle D f hf).choose - (exists_cycle D g hg).choose =
      (D.toCycles 1 2).hom s := by
    apply (ModuleCat.mono_iff_injective
      ((forget₂ (TopModuleCat k) (ModuleCat k)).map (D.iCycles 2))).mp inferInstance
    rw [map_sub]
    exact (congrArg₂ (· - ·) (exists_cycle D f hf).choose_spec
      (exists_cycle D g hg).choose_spec).trans
      (hs.symm.trans (ConcreteCategory.congr_hom (D.toCycles_i 1 2) s).symm)
  apply sub_eq_zero.mp
  unfold classOf
  rw [← map_sub, he]
  exact ConcreteCategory.congr_hom (D.toCycles_comp_homologyπ 1 2) s

private theorem classOf_zero (f : D.X 2) (hf : (D.d 2 3).hom f = 0) (h : f = 0) :
    classOf D f hf = 0 := by
  have he : (exists_cycle D f hf).choose = 0 := by
    apply (ModuleCat.mono_iff_injective
      ((forget₂ (TopModuleCat k) (ModuleCat k)).map (D.iCycles 2))).mp inferInstance
    rw [map_zero]
    exact (exists_cycle D f hf).choose_spec.trans h
  unfold classOf
  rw [he, map_zero]

end Complex

variable {K L : Type u} [Field K] [Field L] [Algebra K L] [Algebra.IsIntegral K L]
local notation "Γ" => (L ≃ₐ[K] L)
local notation "A" => discreteUnitsRepresentation K L
local notation "D" => TopRep.homogeneousCochains A

/-- Homogenize a locally constant one-cochain using the actual Galois action. -/
def unitOne {v : Γ → Lˣ} (hv : IsLocallyConstant v) : (D).X 1 := by
  let t : C(Γ × Γ, A) := ⟨fun p => Additive.ofMul (p.1 • v (p.1⁻¹ * p.2)), by
    have h : Continuous (fun p : Γ × Γ => (Additive.ofMul (v (p.1⁻¹ * p.2)) : A)) :=
      (hv.comp (fun x => (Additive.ofMul x : A))).continuous.comp
        (show Continuous (fun p : Γ × Γ => p.1⁻¹ * p.2) by fun_prop)
    exact (continuous_unitAction K L).comp (continuous_fst.prodMk h)⟩
  refine ⟨t.curry, ?_⟩
  intro g
  ext x y
  change Additive.ofMul (g • ((g⁻¹ * x) • v ((g⁻¹ * x)⁻¹ * (g⁻¹ * y)))) =
    Additive.ofMul (x • v (x⁻¹ * y))
  rw [← mul_smul, mul_inv_cancel_left, mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left]

/-- Homogenize a locally constant two-cochain in the same complex. -/
def unitTwo {a : Γ × Γ → Lˣ} (ha : IsLocallyConstant a) : (D).X 2 := by
  let t : C((Γ × Γ) × Γ, A) := ⟨fun p => Additive.ofMul
    (p.1.1 • a (p.1.1⁻¹ * p.1.2, p.1.2⁻¹ * p.2)), by
    have h : Continuous (fun p : (Γ × Γ) × Γ =>
        (Additive.ofMul (a (p.1.1⁻¹ * p.1.2, p.1.2⁻¹ * p.2)) : A)) :=
      (ha.comp (fun x => (Additive.ofMul x : A))).continuous.comp
        (show Continuous (fun p : (Γ × Γ) × Γ => (p.1.1⁻¹ * p.1.2, p.1.2⁻¹ * p.2)) by fun_prop)
    exact (continuous_unitAction K L).comp ((continuous_fst.fst).prodMk h)⟩
  refine ⟨t.curry.curry, ?_⟩
  intro g
  ext x y z
  change Additive.ofMul (g • ((g⁻¹ * x) • a ((g⁻¹ * x)⁻¹ * (g⁻¹ * y),
    (g⁻¹ * y)⁻¹ * (g⁻¹ * z)))) = Additive.ofMul (x • a (x⁻¹ * y, y⁻¹ * z))
  rw [← mul_smul, mul_inv_cancel_left]
  simp only [mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left]

variable {a b : Gal(L/K) × Gal(L/K) → Lˣ}

theorem unitTwo_cycle (ha : IsLocallyConstant a) (ca : IsMulCocycle₂ a) :
    ((D).d 2 3).hom (unitTwo ha) = 0 := by
  apply Subtype.ext
  ext x y z q
  change Additive.ofMul (y • a (y⁻¹ * z, z⁻¹ * q)) -
    (Additive.ofMul (x • a (x⁻¹ * z, z⁻¹ * q)) -
      (Additive.ofMul (x • a (x⁻¹ * y, y⁻¹ * q)) -
        Additive.ofMul (x • a (x⁻¹ * y, y⁻¹ * z)))) = 0
  have h := congrArg (fun t => Additive.ofMul (x • t)) (ca (x⁻¹ * y) (y⁻¹ * z) (z⁻¹ * q))
  simp only [mul_assoc, mul_inv_cancel_left, smul_mul', ← mul_smul] at h
  rw [sub_eq_zero, sub_sub_eq_add_sub, eq_sub_iff_add_eq]
  exact h.symm

/-- The class of an inhomogeneous locally constant factor set in continuous H². -/
def galoisClass (ha : IsLocallyConstant a) (ca : IsMulCocycle₂ a) :
    continuousUnitCohomology K L 2 := classOf D (unitTwo ha) (unitTwo_cycle ha ca)

/-- A locally constant primitive identifies the two continuous classes. -/
theorem LocallySplit.galoisClass_eq (h : LocallySplit (a / b))
    (ha : IsLocallyConstant a) (ca : IsMulCocycle₂ a)
    (hb : IsLocallyConstant b) (cb : IsMulCocycle₂ b) :
    galoisClass ha ca = galoisClass hb cb := by
  obtain ⟨v, hv, he⟩ := h
  refine classOf_eq D (unitTwo_cycle ha ca) (unitTwo_cycle hb cb) (unitOne hv) ?_
  apply Subtype.ext
  ext x y z
  change Additive.ofMul (y • v (y⁻¹ * z)) - (Additive.ofMul (x • v (x⁻¹ * z)) -
    Additive.ofMul (x • v (x⁻¹ * y))) = Additive.ofMul (x • a (x⁻¹ * y, y⁻¹ * z)) -
    Additive.ofMul (x • b (x⁻¹ * y, y⁻¹ * z))
  have e := congrArg (fun t => Additive.ofMul (x • t)) (he (x⁻¹ * y) (y⁻¹ * z))
  simp only [Pi.div_apply, mul_assoc, mul_inv_cancel_left, smul_mul', smul_div',
    ← mul_smul] at e
  rw [sub_sub_eq_add_sub, add_sub_right_comm]
  exact e

theorem LocallySplit.galoisClass_zero (h : LocallySplit a)
    (ha : IsLocallyConstant a) (ca : IsMulCocycle₂ a) : galoisClass ha ca = 0 := by
  have h₁ : IsLocallyConstant (1 : Γ × Γ → Lˣ) := IsLocallyConstant.one
  have c₁ : IsMulCocycle₂ (1 : Γ × Γ → Lˣ) := by intro x y z; simp
  have he : LocallySplit (a / 1) := by rwa [div_one]
  rw [he.galoisClass_eq ha ca h₁ c₁]
  apply classOf_zero D (unitTwo h₁) (unitTwo_cycle h₁ c₁)
  apply Subtype.ext
  ext x y z
  change Additive.ofMul (x • (1 : Lˣ)) = Additive.ofMul 1
  rw [smul_one]

end Langlands.Endoscopy.Weighted.WeylCup
