import Langlands.Endoscopy.Rigid.Global.GeometricEvaluation

/-! # Interpolating local functions by geometric adeles

The smooth local induction in Kaletha, *Global rigid inner forms*, §3.5,
realized directly in the tensor product with the full adele ring.
-/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global.GeometricAdeles

open Galois Langlands.Global
open scoped TensorProduct

universe u

variable {F : Type u} [Field F] [NumberField F]

/-- A locally constant function on the absolute Galois group descends to a
finite Galois quotient, with no equivariance required. -/
theorem exists_finite_function {A : Type*} (f : Gal(AlgebraicClosure F/F) → A)
    (hf : IsLocallyConstant f) :
    ∃ E : FiniteGaloisIntermediateField F (AlgebraicClosure F),
      ∃ g : Gal(E/F) → A, ∀ t : Gal(AlgebraicClosure F/F), g (t.restrictNormal E) = f t := by
  let U := {p : Gal(AlgebraicClosure F/F) × Gal(AlgebraicClosure F/F) | f (p.1 * p.2) = f p.2}
  have ho : IsOpen U :=
    ((hf.comp_continuous (continuous_fst.mul continuous_snd)).prodMk
      (hf.comp_continuous continuous_snd)) (Set.diagonal A)
  have hs : ({1} : Set Gal(AlgebraicClosure F/F)) ×ˢ Set.univ ⊆ U := by
    rintro ⟨s, t⟩ ⟨(rfl : s = 1), _⟩
    exact congrArg f (one_mul t)
  obtain ⟨V, W, hV, -, h1, ht, hw⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_univ ho hs
  obtain ⟨E, hfin, hnormal, he⟩ :=
    (krullTopology_mem_nhds_one_iff_of_normal F (AlgebraicClosure F) V).mp
      (hV.mem_nhds (h1 (Set.mem_singleton 1)))
  let ρ := AlgEquiv.restrictNormalHom (F := F) (K₁ := AlgebraicClosure F) E
  choose s h using (AlgEquiv.restrictNormalHom_surjective (K₁ := E) (AlgebraicClosure F)
    (F := F))
  let E' : FiniteGaloisIntermediateField F (AlgebraicClosure F) :=
    { toIntermediateField := E, isGalois := {} }
  refine ⟨E', fun x => f (s x), fun t => ?_⟩
  have hk : s (ρ t) * t⁻¹ ∈ E.fixingSubgroup := by
    rw [← E.restrictNormalHom_ker, MonoidHom.mem_ker, map_mul, map_inv, h]
    exact mul_inv_cancel _
  have hst : f (s (ρ t) * t⁻¹ * t) = f t :=
    hw (a := (s (ρ t) * t⁻¹, t)) ⟨he hk, ht (Set.mem_univ t)⟩
  rw [inv_mul_cancel_right] at hst
  exact hst

open scoped Classical in
/-- Extension by zero of an element of one completion. -/
def single : (v : Place F) → Completion v → Adeles F
  | .inl w, x => (Pi.single w x, 0)
  | .inr w, x => (0, RestrictedProduct.single (fun u : FinitePlace F => u.adicCompletionIntegers F) w x)

theorem atPlace_single (v : Place F) (x : Completion v) : atPlace v (single v x) = x := by
  classical
  cases v with
  | inl w => exact Pi.single_eq_same w x
  | inr w => exact Pi.single_eq_same w x

theorem atPlace_single_ne {v w : Place F} (h : w ≠ v) (x : Completion v) :
    atPlace w (single v x) = 0 := by
  classical
  cases v <;> cases w
  · exact Pi.single_eq_of_ne (fun e => h (congrArg Sum.inl e)) x
  · rfl
  · rfl
  · exact Pi.single_eq_of_ne (fun e => h (congrArg Sum.inr e)) x

variable (ι : PlaceEmbeddings F (AlgebraicClosure F)) (v : Place F)

/-- Interpolate at all conjugates of `v` and vanish away from `v`. -/
theorem exists_local (f : Gal(AlgebraicClosure F/F) → AlgebraicClosure (Completion v))
    (hf : IsLocallyConstant f) (he : ∀ d t, f (decomp ι v d * t) = d (f t)) :
    ∃ x : GeometricAdeles F, (∀ t, evaluate ι v t x = f t) ∧
      ∀ w : Place F, w ≠ v → ∀ t, evaluate ι w t x = 0 := by
  obtain ⟨E, g, hg⟩ := exists_finite_function f hf
  let := Fintype.ofFinite Gal(E/F)
  let j := (embedding ι v).comp E.toIntermediateField.val
  let b := conjugateBasis E
  let δ := fun d => (decomp ι v d).restrictNormal E
  have hδ : ∀ d x, j (δ d x) = d (j x) := by
    intro d x
    exact (congrArg (embedding ι v) (AlgEquiv.restrictNormal_commutes (decomp ι v d) E x)).trans
      (decompositionHom_apply (embedding ι v) d _)
  have hge : ∀ d σ, g (δ d * σ) = d (g σ) := by
    intro d σ
    obtain ⟨t, rfl⟩ := AlgEquiv.restrictNormalHom_surjective (K₁ := E) (AlgebraicClosure F) σ
    change g (AlgEquiv.restrictNormalHom E (decomp ι v d) * AlgEquiv.restrictNormalHom E t) =
      d (g (t.restrictNormal E))
    rw [← map_mul, hg]
    exact (hg _).trans (he d t)
  obtain ⟨a, ha, -⟩ := ShapiroInterpolation.existsUnique_expansion j b δ hδ g hge
  refine ⟨∑ i, (b i : AlgebraicClosure F) ⊗ₜ[F] single v (a i), fun t => ?_, fun w hw t => ?_⟩
  · rw [evaluate_expansion]
    simp only [atPlace_single]
    exact (ha _).trans (hg t)
  · simp only [map_sum, evaluate_tmul, atPlace_single_ne hw, map_zero, mul_zero, Finset.sum_const_zero]

/-- Local evaluation on units. -/
def evaluateUnit (t : Gal(AlgebraicClosure F/F)) :
    (GeometricAdeles F)ˣ →* (AlgebraicClosure (Completion v))ˣ :=
  Units.map (evaluate ι v t).toMonoidHom

theorem ext_units {x y : (GeometricAdeles F)ˣ}
    (h : ∀ w t, evaluateUnit ι w t x = evaluateUnit ι w t y) : x = y :=
  Units.ext (ext ι fun w t => congrArg Units.val (h w t))

theorem evaluateUnit_actUnits (t σ : Gal(AlgebraicClosure F/F)) (x : (GeometricAdeles F)ˣ) :
    evaluateUnit ι v t (actUnits σ x) = evaluateUnit ι v (t * σ) x :=
  Units.ext (evaluate_act ι v t σ x.val)

variable (f : Gal(AlgebraicClosure F/F) → (AlgebraicClosure (Completion v))ˣ)
    (hf : IsLocallyConstant f) (he : ∀ d t, f (decomp ι v d * t) = d • f t)

include hf he in
private theorem exists_one_off : ∃ x : GeometricAdeles F, (∀ t, evaluate ι v t x = (f t).val) ∧
    ∀ w : Place F, w ≠ v → ∀ t, evaluate ι w t x = 1 := by
  obtain ⟨x, hx, hx'⟩ := exists_local ι v (fun t => (f t).val - 1)
    (hf.comp (fun z => z.val - 1)) (by
      intro d t
      rw [he, map_sub, map_one]
      rfl)
  exact ⟨x + 1, fun t => by rw [map_add, hx, map_one, sub_add_cancel],
    fun w hw t => by rw [map_add, hx' w hw, map_one, zero_add]⟩

include hf he in
theorem exists_local_unit : ∃ x : (GeometricAdeles F)ˣ, (∀ t, evaluateUnit ι v t x = f t) ∧
    ∀ w : Place F, w ≠ v → ∀ t, evaluateUnit ι w t x = 1 := by
  obtain ⟨x, hx, hx'⟩ := exists_one_off ι v f hf he
  obtain ⟨y, hy, hy'⟩ := exists_one_off ι v (fun t => (f t)⁻¹) hf.inv (by
    intro d t
    rw [he, smul_inv'])
  have heq : x * y = 1 := by
    apply ext ι
    intro w t
    rw [map_mul, map_one]
    by_cases hw : w = v
    · subst w
      rw [hx, hy]
      exact (f t).val_inv
    · rw [hx' w hw, hy' w hw, one_mul]
  exact ⟨⟨x, y, heq, (mul_comm _ _).trans heq⟩, fun t => Units.ext (hx t),
    fun w hw t => Units.ext (hx' w hw t)⟩

/-- A smooth equivariant function on the absolute Galois group, inserted at
one place and extended by the multiplicative identity elsewhere. -/
def localUnit : (GeometricAdeles F)ˣ := (exists_local_unit ι v f hf he).choose

theorem evaluateUnit_localUnit (t : Gal(AlgebraicClosure F/F)) :
    evaluateUnit ι v t (localUnit ι v f hf he) = f t :=
  (exists_local_unit ι v f hf he).choose_spec.1 t

theorem evaluateUnit_localUnit_ne {w : Place F} (h : w ≠ v) (t : Gal(AlgebraicClosure F/F)) :
    evaluateUnit ι w t (localUnit ι v f hf he) = 1 :=
  (exists_local_unit ι v f hf he).choose_spec.2 w h t

end Langlands.Endoscopy.Rigid.Global.GeometricAdeles
