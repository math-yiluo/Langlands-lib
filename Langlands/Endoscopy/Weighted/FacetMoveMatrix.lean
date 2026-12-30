import Langlands.Endoscopy.Weighted.FacetMoveNearby
import Langlands.Endoscopy.Weighted.FacetFixerTopologyProof
import Langlands.Endoscopy.Weighted.FacetFixesRationalProof
import Langlands.Endoscopy.Weighted.FacetTameSplitFieldProof
import Langlands.Endoscopy.Weighted.FacetSplitBoundExtension
import Langlands.Endoscopy.Weighted.FacetPositionDescentReduction
import Langlands.Endoscopy.Weighted.FacetOriginModel
import Langlands.Endoscopy.Weighted.FacetVertex

/-! # Matrix tests for apartment moves -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet.Move

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard
open Henniart.Laumon FixerTopology LocalGalois.Separable
open scoped CategoryTheory.MonObj GeometricLie

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 100000

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A}
  {P : TameGrading B} {t s : Transport R k} {v w v' w' : ToralPoint D ℚ} {e : ℕ}

local notation "Ω" => SeparableClosure F
local notation "ν" => LocalField.algebraicExtensionAddValuation F (SeparableClosure F)
local notation "ι" => Fin (Module.finrank ℤ D.X) ⊕ R
local notation "pts" C => GeometricLie.Points (SeparableClosure F) (Chart.G C)

attribute [local instance] Chart.rootsFinite

open private basisPoint basisPoint_apply_basis from Langlands.Endoscopy.Weighted.FacetTameSplitFieldProof

/-- Collect the toral indices into one block. -/
def block : ι → Option R := Sum.elim (fun _ => none) some

variable (C : Chart R P)

/-- The integral dual basis for the toral part, and the chosen root vectors. -/
def axis : ι → Additive (lieKernel C.G Ω) :=
  Sum.elim (fun j => C.expand (basisPoint (Module.finBasis ℤ D.X) j, 0)) C.root

open scoped Classical in
theorem coords_axis (i j : ι) : coords C (axis C i) j = if j = i then 1 else 0 := by
  cases i with
  | inl i =>
    cases j <;> simp [coords, readBasis, axis, basisPoint_apply_basis]
  | inr a =>
    cases j <;> simp [coords, readBasis, axis, Denominator.expand_symm_root, Pi.single_apply]

theorem sum_axis (X : Additive (lieKernel C.G Ω)) :
    ∑ i, coords C X i • axis C i = X := by
  classical
  apply coords_injective C
  funext j
  simp only [map_sum, Finset.sum_apply, map_smul, Pi.smul_apply, coords_axis, smul_eq_mul,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

theorem bound_iff (v : ToralPoint D ℚ) (d : ℚ) (X : Additive (lieKernel C.G Ω)) :
    C.splitBound v d X ↔ ∀ i : ι,
      (((d - coordShift v (block i) : ℚ) : ℝ) : WithTop ℝ) ≤ ν (coords C X i) := by
  constructor
  · rintro ⟨ht, hr⟩ (j | a)
    · simpa [block, coordShift, coords, readBasis] using ht (Module.finBasis ℤ D.X j)
    · exact hr a
  · intro h
    refine ⟨le_ord_of_basis (Module.finBasis ℤ D.X) _ _ (fun j => ?_), fun a => h (.inr a)⟩
    simpa [block, coordShift, coords, readBasis] using h (.inl j)

theorem bound_axis (v : ToralPoint D ℚ) (i : ι) :
    C.splitBound v (coordShift v (block i)) (axis C i) := by
  classical
  apply (bound_iff C _ _ _).mpr
  intro j
  by_cases hj : j = i
  · subst j
    simp [coords_axis]
  · simp [coords_axis, hj]

/-- Indices are in input, output order. -/
def entry (q : pts C) (i j : ι) : Ω := coords C (adjoint C.G Ω q (axis C i)) j

/-- Forward preservation, expressed in a single chart. -/
def Sends (q : pts C) (v w : ToralPoint D ℚ) : Prop :=
  ∀ d X, C.splitBound v d X → C.splitBound w d (adjoint C.G Ω q X)

/-- The filtration inequality on every vector is equivalent to its matrix test. -/
theorem sends_iff (q : pts C) (v w : ToralPoint D ℚ) :
    Sends C q v w ↔ ∀ i j,
      (((coordShift v (block i) - coordShift w (block j) : ℚ) : ℝ) : WithTop ℝ) ≤
        ν (entry C q i j) := by
  constructor
  · exact fun h i => (bound_iff C _ _ _).mp (h _ _ (bound_axis C v i))
  · intro h d X hX
    rw [← sum_axis C X, map_sum]
    apply FixesRational.splitBound_sum C w
    intro i _
    rw [map_smul]
    exact FixesRational.splitBound_smul C w _ ((bound_iff C _ _ _).mp hX i)
      ((bound_iff C _ _ _).mpr (h i))

/-- The nonzero entries have valuations in the specified grid. -/
def Grid (e : ℕ) (q : pts C) : Prop :=
  ∀ i j, entry C q i j ≠ 0 → ∃ z : ℚ, OnGrid e z ∧ ν (entry C q i j) = ((z : ℝ) : WithTop ℝ)

/-- The entries where the matrix bound is attained, grouped by blocks. -/
def Tight (q : pts C) (v w : ToralPoint D ℚ) (a b : Option R) : Prop :=
  (a = none ∧ b = none) ∨ ∃ i j, block i = a ∧ block j = b ∧
    ν (entry C q i j) = (((coordShift v a - coordShift w b : ℚ) : ℝ) : WithTop ℝ)

variable {C}

theorem Grid.mono {g₀ : GeometricLie.Points (SeparableClosure F) C.G}
    (h : Grid C e g₀) {e' : ℕ} (he : e ∣ e') : Grid C e' g₀ := by
  intro i j hne
  obtain ⟨z, hz, hval⟩ := h i j hne
  exact ⟨z, hz.mono he, hval⟩

theorem Grid.tame {g₀ : GeometricLie.Points (SeparableClosure F) C.G}
    (h : Grid C e g₀) (he : ¬ ringChar k ∣ e)
    (a b : Option R) (hab : Tight C g₀ v w a b) : ¬ ringChar k ∣ (coordShift v a - coordShift w b).den := by
  rcases hab with ⟨rfl, rfl⟩ | ⟨i, j, -, -, hij⟩
  · simpa [coordShift] using (CharP.char_is_prime k (ringChar k)).not_dvd_one
  obtain ⟨z, hz, heq⟩ := h i j (by intro h0; rw [h0, AddValuation.map_zero] at hij; exact WithTop.coe_ne_top hij.symm)
  have : z = coordShift v a - coordShift w b := by exact_mod_cast WithTop.coe_injective (heq.symm.trans hij)
  rw [← this]
  exact hz.primeDen he

theorem Grid.transfer {g₀ : GeometricLie.Points (SeparableClosure F) C.G}
    (h : Grid C e g₀) (ha : Wild.Adjustment R (ringChar k) e v w v' w')
    (hs : Sends C g₀ v' w') : Sends C g₀ v w := by
  apply (sends_iff C g₀ v w).mpr
  intro i j
  by_cases hij : entry C g₀ i j = 0
  · simp [hij]
  obtain ⟨z, hz, heq⟩ := h i j hij
  have hb := (sends_iff C g₀ v' w').mp hs i j
  rw [heq] at hb ⊢
  exact_mod_cast (ha.near _ _ z hz).2 (by exact_mod_cast hb)

theorem Grid.adjust {g₀ : GeometricLie.Points (SeparableClosure F) C.G}
    (h : Grid C e g₀) (ha : Wild.Adjustment R (ringChar k) e v w v' w')
    (hs : Sends C g₀ v w) (hl : Wild.Link (ringChar k) v w (Tight C g₀ v w)) : Sends C g₀ v' w' := by
  apply (sends_iff C g₀ v' w').mpr
  intro i j
  by_cases hij : entry C g₀ i j = 0
  · simp [hij]
  obtain ⟨z, hz, heq⟩ := h i j hij
  have hb := (sends_iff C g₀ v w).mp hs i j
  rw [heq] at hb ⊢
  have hh : coordShift v (block i) - coordShift w (block j) ≤ z := by exact_mod_cast hb
  suffices coordShift v' (block i) - coordShift w' (block j) ≤ z by exact_mod_cast this
  rcases hh.eq_or_lt with h' | h'
  · have hm := ha.matchOn _ hl (block i) (block j) (.inr ⟨i, j, rfl, rfl, by rw [heq, h']⟩)
    have sub (x y : ToralPoint D ℚ) (a : Option R) :
        coordShift (x - y) a = coordShift x a - coordShift y a := by cases a <;> simp [coordShift]
    rw [sub, sub] at hm
    linarith
  · exact (lt_of_not_ge (fun hge => h'.not_ge ((ha.near _ _ z hz).1 hge))).le

section CommonGrid

private theorem defined_over (h : C.Realizes t) :
    ∃ m : TameIndex (ringChar k), C.RationalOver (B.kummerField m).val := by
  obtain ⟨m, hm⟩ := C.exists_kummerField_rationalOver h
  have fix (σ : Gal(Ω/F)) (hσ : ∀ z : B.kummerField m, σ z.val = z.val) :
      σ ∈ (B.kummerField m).fixingSubgroup :=
    (IntermediateField.mem_fixingSubgroup_iff _ _).mpr fun x hx => hσ ⟨x, hx⟩
  exact ⟨m, fun σ hσ => (hm σ (fix σ hσ)).1, fun σ hσ => (hm σ (fix σ hσ)).2⟩

private theorem coords_smul {m : TameIndex (ringChar k)}
    (h : C.RationalOver (B.kummerField m).val) {σ : Gal(Ω/F)}
    (hσ : σ ∈ (B.kummerField m).fixingSubgroup) (X : Additive (lieKernel C.G Ω)) (i : ι) :
    coords C (σ • X) i = σ (coords C X i) := by
  obtain ⟨⟨Y, z⟩, rfl⟩ := C.expand.surjective X
  have fix (a : B.kummerField m) : σ a.val = a.val :=
    (IntermediateField.mem_fixingSubgroup_iff _ _).mp hσ _ a.property
  rw [h.smul_expand σ fix]
  simp only [coords, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  cases i <;> rfl

private theorem fixed_axis {m : TameIndex (ringChar k)}
    (h : C.RationalOver (B.kummerField m).val) {σ : Gal(Ω/F)}
    (hσ : σ ∈ (B.kummerField m).fixingSubgroup) (i : ι) : σ • axis C i = axis C i := by
  classical
  apply coords_injective C
  funext j
  rw [coords_smul h hσ, coords_axis]
  split <;> simp

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem fixed_adjoint (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
    (σ : Gal(Ω/F)) (n : rationalPoints G) (X : Additive (lieKernel G Ω)) (hX : σ • X = X) :
    σ • adjoint G Ω (geometricPoint G n) X = adjoint G Ω (geometricPoint G n) X := by
  have hn : σ • geometricPoint G n = geometricPoint G n := PositionDescent.smul_rational G n σ
  rw [PositionDescent.smul_adjoint, hn, hX]

private theorem grid_of_fixed {m : TameIndex (ringChar k)}
    (q : GeometricLie.Points Ω C.G)
    (h : ∀ σ ∈ (B.kummerField m).fixingSubgroup, ∀ i j, σ (entry C q i j) = entry C q i j) :
    Grid C m.val q := by
  intro i j hij
  have hz : entry C q i j ∈ (Denominator.stage B m).restrictScalars F := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup ((Denominator.stage B m).restrictScalars F),
      IntermediateField.mem_fixedField_iff]
    intro σ hσ
    apply h σ _ i j
    apply (B.mem_fixingSubgroup_kummerField m).mpr
    rw [IntermediateField.mem_fixingSubgroup_iff] at hσ
    refine ⟨hσ _ (show B.root m ∈ Denominator.stage B m from
      IntermediateField.mem_adjoin_simple_self _ _), fun ζ hζ => ?_⟩
    exact hσ _ ((Denominator.stage B m).algebraMap_mem ⟨ζ, A.mem_inertiaFixedField_of_pow_eq_one m hζ⟩)
  obtain ⟨n, hn⟩ := Denominator.stage_addValuation B m hz hij
  refine ⟨n / (m.val : ℚ), ⟨n, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr m.2.1.ne')⟩, ?_⟩
  simpa using hn

/-- A single tame grid for all rational moves between the charts, in both directions. -/
theorem exists_grid (g : GeometricLie.Points Ω C.G) (ht : C.Realizes t)
    (hs : (C.rechart g).Realizes s) :
    ∃ e : ℕ, 0 < e ∧ ¬ ringChar k ∣ e ∧ ∀ n : rationalPoints C.G,
      Grid C e (g⁻¹ * geometricPoint C.G n) ∧ Grid C e (g⁻¹ * geometricPoint C.G n)⁻¹ := by
  obtain ⟨a, ha⟩ := defined_over ht
  obtain ⟨b, hb⟩ := defined_over hs
  let m := TameIndex.mul (CharP.char_is_prime k (ringChar k)) a b
  have h₁ : (B.kummerField m).fixingSubgroup ≤ (B.kummerField a).fixingSubgroup :=
    IntermediateField.fixingSubgroup_le (B.kummerField_mono (dvd_mul_right a.val b.val))
  have h₂ : (B.kummerField m).fixingSubgroup ≤ (B.kummerField b).fixingSubgroup :=
    IntermediateField.fixingSubgroup_le (B.kummerField_mono (dvd_mul_left b.val a.val))
  refine ⟨m.val, m.2.1, m.2.2, fun n => ⟨grid_of_fixed (m := m) _ ?_, grid_of_fixed (m := m) _ ?_⟩⟩
  · intro σ hσ i j
    rw [entry, map_mul, Module.End.mul_apply]
    change σ (coords (C.rechart g) (adjoint C.G Ω (geometricPoint C.G n) (axis C i)) j) =
      coords (C.rechart g) (adjoint C.G Ω (geometricPoint C.G n) (axis C i)) j
    rw [← coords_smul hb (h₂ hσ)]
    exact congrArg (fun X => coords (C.rechart g) X j)
      (fixed_adjoint C.G σ n _ (fixed_axis ha (h₁ hσ) i))
  · intro σ hσ i j
    have he : adjoint C.G Ω g (axis C i) = axis (C.rechart g) i := by
      cases i with
      | inl => rfl
      | inr a =>
        change adjoint C.G Ω g (C.root a) = (C.rechart g).root a
        simp only [Chart.root, Chart.rechart]
        rw [map_mul (adjoint C.G Ω) g C.g]
        rfl
    rw [entry, mul_inv_rev, inv_inv, ← map_inv, map_mul, Module.End.mul_apply, he,
      ← coords_smul ha (h₁ hσ)]
    exact congrArg (fun X => coords C X j)
      (fixed_adjoint C.G σ n⁻¹ _ (fixed_axis hb (h₂ hσ) i))

end CommonGrid

/-- Read the bound component of a move in both directions. -/
theorem sends_both_iff (g : GeometricLie.Points Ω C.G) (n : rationalPoints C.G) :
    (Sends C (g⁻¹ * geometricPoint C.G n) v w ∧ Sends C (g⁻¹ * geometricPoint C.G n)⁻¹ w v) ↔
    ∀ d X, (C.rechart g).splitBound w d (C.geometricAdjoint n X) ↔ C.splitBound v d X := by
  let q := g⁻¹ * geometricPoint C.G n
  have eh (d : ℚ) (X : Additive (lieKernel C.G Ω)) :
      (C.rechart g).splitBound w d (C.geometricAdjoint n X) ↔
      C.splitBound w d (adjoint C.G Ω q X) := by
    unfold q
    rw [C.rechart_bound, map_mul, Module.End.mul_apply]
    rfl
  simp only [eh]
  constructor
  · rintro ⟨hf, hr⟩ d X
    refine ⟨fun hX => ?_, hf d X⟩
    have h := hr d _ hX
    change C.splitBound v d (adjoint C.G Ω q⁻¹ (adjoint C.G Ω q X)) at h
    rwa [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply] at h
  · intro h
    refine ⟨fun d X => (h d X).mpr, fun d X hX => (h d _).mp ?_⟩
    change C.splitBound w d (adjoint C.G Ω q (adjoint C.G Ω q⁻¹ X))
    rwa [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]

end Langlands.Endoscopy.Weighted.Facet.Move
