import Langlands.BaseChange.Unitary.SimilitudeTorusCohomology
import Langlands.Global.AdelicGroupLocalPoints
import Langlands.Global.AdelicCoordinateInclusions

/-! # Inserting one local component into the ambient norm resolution -/

noncomputable section

open Langlands.Global Langlands.Global.AdelicGroupPoints NumberField
open scoped TensorProduct

namespace Langlands.BaseChange.Unitary.SimilitudeTorus

set_option autoImplicit false

section Family

variable {k A I : Type} [Field k] [CommRing A] [Algebra k A] {F : I → Type}
  [∀ i, CommRing (F i)] [∀ i, Algebra k (F i)]

/-- The projections determine elements and allow extension by zero. -/
structure HasSingleComponents (f : ∀ i, A →ₐ[k] F i) : Prop where
  ext : ∀ {x y : A}, (∀ i, f i x = f i y) → x = y
  single : ∀ i (x : F i), ∃ y : A, f i y = x ∧ ∀ j, j ≠ i → f j y = 0

variable {f : ∀ i, A →ₐ[k] F i}

theorem HasSingleComponents.unit (h : HasSingleComponents f) (i : I) (x : (F i)ˣ) :
    ∃ y : Aˣ, Units.map (f i).toMonoidHom y = x ∧
      ∀ j, j ≠ i → Units.map (f j).toMonoidHom y = 1 := by
  obtain ⟨a, ha, ha'⟩ := h.single i (x.val - 1)
  obtain ⟨b, hb, hb'⟩ := h.single i ((x⁻¹).val - 1)
  have he : (a + 1) * (b + 1) = 1 := by
    apply h.ext
    intro j
    by_cases hj : j = i
    · subst j
      rw [map_mul, map_add, map_add, ha, hb, map_one, sub_add_cancel, sub_add_cancel, Units.mul_inv]
    · rw [map_mul, map_add, map_add, ha' j hj, hb' j hj, map_one, zero_add, one_mul]
  refine ⟨⟨a + 1, b + 1, he, (mul_comm _ _).trans he⟩, Units.ext ?_, fun j hj => Units.ext ?_⟩
  · change f i (a + 1) = x.val
    rw [map_add, ha, map_one, sub_add_cancel]
  · change f j (a + 1) = 1
    rw [map_add, ha' j hj, map_one, zero_add]

theorem HasSingleComponents.tensor (h : HasSingleComponents f) (K : Type) [Field K] [Algebra k K] :
    HasSingleComponents (F := fun i => K ⊗[k] F i) (fun i => fixedMap K (f i)) where
  ext := by
    intro x y heq
    let b := Module.Free.chooseBasis k K
    apply (Algebra.TensorProduct.comm k K A).injective
    apply (b.baseChange A).repr.injective
    apply Finsupp.ext
    intro a
    apply h.ext
    intro i
    have he (z : K ⊗[k] A) :
        f i ((b.baseChange A).repr (Algebra.TensorProduct.comm k K A z) a) =
        (b.baseChange (F i)).repr (Algebra.TensorProduct.comm k K (F i) (fixedMap K (f i) z)) a := by
      induction z using TensorProduct.inductionOn with
      | tmul p q => simp [fixedMap]
      | add p q hp hq => simp only [map_add, Finsupp.add_apply, hp, hq]
    rw [he, he, heq i]
  single := by
    intro i x
    induction x using TensorProduct.inductionOn with
    | tmul a b =>
      obtain ⟨c, hc, hc'⟩ := h.single i b
      refine ⟨a ⊗ₜ[k] c, ?_, fun j hj => ?_⟩
      · change a ⊗ₜ[k] f i c = _
        rw [hc]
      · change a ⊗ₜ[k] f j c = 0
        rw [hc' j hj, TensorProduct.tmul_zero]
    | add a b ha hb =>
      obtain ⟨c, hc, hc'⟩ := ha
      obtain ⟨d, hd, hd'⟩ := hb
      refine ⟨c + d, by rw [map_add, hc, hd], fun j hj => ?_⟩
      rw [map_add, hc' j hj, hd' j hj, zero_add]

end Family

open HeckeFunctionalEquation

variable (k : Type) [Field k] [NumberField k]

theorem adeleProjection_hasSingleComponents :
    HasSingleComponents (F := fun i => placeCompletion k i) (adeleProjection k) where
  ext := by
    intro x y h
    apply Prod.ext
    · funext v
      exact h (.inl v)
    · apply IsDedekindDomain.FiniteAdeleRing.ext
      intro v
      exact h (.inr v)
  single := by
    classical
    rintro (v|v) x
    · refine ⟨infiniteAdditiveInclusion k v x, ?_, ?_⟩
      · exact Pi.single_eq_same v x
      · rintro (w|w) hw
        · exact Pi.single_eq_of_ne (show w ≠ v from fun h => hw (congrArg Sum.inl h)) x
        · rfl
    · refine ⟨finiteAdditiveInclusion k v x, ?_, ?_⟩
      · exact Pi.single_eq_same v x
      · rintro (w|w) hw
        · rfl
        · exact Pi.single_eq_of_ne (show w ≠ v from fun h => hw (congrArg Sum.inr h)) x

variable (K P : Type) [Field K] [Algebra k K] [Field P] [Algebra K P]

theorem exists_ambient_atPlace (v : Place k) (x : Ambient k K P (placeCompletion k v)) :
    ∃ y : Ambient k K P (Adeles k), ambientMap (adeleProjection k v) y = x ∧
      ∀ w, w ≠ v → ambientMap (adeleProjection k w) y = 1 := by
  have h := adeleProjection_hasSingleComponents k
  obtain ⟨a, ha, ha'⟩ := ((h.tensor K).tensor P).unit v x.1
  obtain ⟨b, hb, hb'⟩ := h.unit v x.2
  exact ⟨(a, b), Prod.ext ha hb, fun w hw => Prod.ext (ha' w hw) (hb' w hw)⟩

end Langlands.BaseChange.Unitary.SimilitudeTorus
