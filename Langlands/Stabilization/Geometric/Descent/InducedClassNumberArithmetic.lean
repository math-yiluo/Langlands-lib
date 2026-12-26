import Langlands.TraceFormula.LocalIntegralProduct
import Langlands.ClassFieldTheory.Global.FiniteDivisorFractionalIdeal
import Langlands.ClassFieldTheory.Global.PrincipalIdeleDivisor
import Mathlib.NumberTheory.NumberField.ClassNumber

/-! # Class groups and integral units of local base-change algebras

For a number field `E` over the number field `F` and a finite place `v` of `F`, a unit of
`F_v ⊗_F E` has an order at each place of `E` above `v` (`placeOrder`). A family of such units
that is `1` at all but finitely many `v` has a divisor of `E` (`familyDivisor`) and an ideal
class in `ClassGroup (𝓞 E)` (`familyClass`). Two families with the same class differ, up to a
unit of `E`, by units of order zero everywhere (`exists_placeOrder_eq_zero`).

For a finite family of number fields `E i`, the product `∏ᵢ F_v ⊗_F E i` (`LocalAlgebra`) has
the compact subgroup `integralUnits` of units integral together with their inverses
(`isCompact_integralUnits`), and two finitely supported families with the same classes in every
`ClassGroup (𝓞 (E i))` differ, up to a unit of `∏ᵢ E i`, by elements of these subgroups
(`exists_mem_integralUnits`). The selection lemma
`exists_finset_of_finite_classes` turns the finiteness of the class groups into a finite list
of representatives.
-/

noncomputable section

set_option autoImplicit false

universe u

namespace Langlands.Stabilization.Geometric.Descent.InducedClassNumber

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Filter
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.TraceFormula
open Langlands.ClassFieldTheory.Global
open scoped NumberField TensorProduct nonZeroDivisors FiniteExtension

/-- If a map to a finite type sends two elements satisfying `P` to the same value only when
they are related by `R`, then finitely many elements satisfying `P` relate to every element
satisfying `P`. -/
theorem exists_finset_of_finite_classes {X Q : Type*} [Finite Q] (P : X → Prop) (κ : X → Q)
    (R : X → X → Prop) (h : ∀ b z, P b → P z → κ b = κ z → R b z) :
    ∃ B : Finset X, (∀ b ∈ B, P b) ∧ ∀ z, P z → ∃ b ∈ B, R b z := by
  classical
  let := Fintype.ofFinite Q
  by_cases h0 : ∃ x, P x
  · obtain ⟨x₀, hx₀⟩ := h0
    let g : Q → X := fun q => if hq : ∃ x, P x ∧ κ x = q then hq.choose else x₀
    have hg : ∀ q, P (g q) := by
      intro q
      simp only [g]
      split_ifs with hq
      · exact hq.choose_spec.1
      · exact hx₀
    refine ⟨Finset.univ.image g, ?_, ?_⟩
    · intro b hb
      obtain ⟨q, -, rfl⟩ := Finset.mem_image.mp hb
      exact hg q
    · intro z hz
      have hq : ∃ x, P x ∧ κ x = κ z := ⟨z, hz, rfl⟩
      refine ⟨g (κ z), Finset.mem_image_of_mem _ (Finset.mem_univ _), h _ _ (hg _) hz ?_⟩
      simp only [g, hq, ↓reduceDIte]
      exact hq.choose_spec.2
  · exact ⟨∅, by simp, fun z hz => (h0 ⟨z, hz⟩).elim⟩

variable {F : Type u} [Field F] [NumberField F]

section Field

variable (E : Type u) [Field E] [NumberField E] [Algebra F E]

/-- The coordinate at a place `q` of `E` above `v` of a unit of `F_v ⊗_F E`. -/
def placeCoordinate (v : Langlands.Global.FinitePlace F) (q : FinitePlacesAbove E v) :
    (LocalBaseChangeAlgebra F E (.inr v))ˣ →* (q.1.adicCompletion E)ˣ :=
  Units.map ((Pi.evalRingHom (fun q : FinitePlacesAbove E v => q.1.adicCompletion E) q).comp
    (finiteTensorMap (L := E) v).toRingHom).toMonoidHom

theorem val_placeCoordinate (v : Langlands.Global.FinitePlace F) (q : FinitePlacesAbove E v)
    (y : (LocalBaseChangeAlgebra F E (.inr v))ˣ) :
    (placeCoordinate E v q y : q.1.adicCompletion E) =
      finiteTensorMap (L := E) v (y : LocalBaseChangeAlgebra F E (.inr v)) q :=
  rfl

/-- The order at a place `q` of `E` above `v` of a unit of `F_v ⊗_F E`. -/
def placeOrder (v : Langlands.Global.FinitePlace F) (q : FinitePlacesAbove E v)
    (y : (LocalBaseChangeAlgebra F E (.inr v))ˣ) : ℤ :=
  -Multiplicative.toAdd (unitsExponent q.1 (placeCoordinate E v q y))

theorem placeOrder_mul (v : Langlands.Global.FinitePlace F) (q : FinitePlacesAbove E v)
    (y y' : (LocalBaseChangeAlgebra F E (.inr v))ˣ) :
    placeOrder E v q (y * y') = placeOrder E v q y + placeOrder E v q y' := by
  simp only [placeOrder, map_mul, toAdd_mul]
  ring

theorem placeOrder_inv (v : Langlands.Global.FinitePlace F) (q : FinitePlacesAbove E v)
    (y : (LocalBaseChangeAlgebra F E (.inr v))ˣ) :
    placeOrder E v q y⁻¹ = -placeOrder E v q y := by
  simp only [placeOrder, map_inv, toAdd_inv]

theorem placeOrder_one (v : Langlands.Global.FinitePlace F) (q : FinitePlacesAbove E v) :
    placeOrder E v q 1 = 0 := by
  simp [placeOrder]

/-- The units of `E` inside `F_v ⊗_F E`, as `a ↦ 1 ⊗ a`. -/
def localUnit (v : Langlands.Global.FinitePlace F) : Eˣ →* (LocalBaseChangeAlgebra F E (.inr v))ˣ :=
  Units.map (Algebra.TensorProduct.includeRight :
    E →ₐ[F] placeCompletion F (.inr v) ⊗[F] E).toMonoidHom

omit [NumberField E] in
theorem val_localUnit (v : Langlands.Global.FinitePlace F) (a : Eˣ) :
    (localUnit E v a : LocalBaseChangeAlgebra F E (.inr v)) =
      (1 : placeCompletion F (.inr v)) ⊗ₜ[F] (a : E) :=
  rfl

/-- The order of a global unit at a place is its multiplicity in the principal fractional
ideal. -/
theorem placeOrder_localUnit (v : Langlands.Global.FinitePlace F) (q : FinitePlacesAbove E v) (a : Eˣ) :
    placeOrder E v q (localUnit E v a) =
      FractionalIdeal.count E q.1 (FractionalIdeal.spanSingleton (𝓞 E)⁰ (a : E)) := by
  rw [← principalIdeleDivisorFormula E q.1 a, ideleOrder, placeOrder]
  congr 3
  apply Units.ext
  rw [ideleCoordinate_unitEmbedding, val_placeCoordinate, val_localUnit]
  exact finiteTensorMap_one_tmul v (a : E) q

/-- A unit of order zero at every place above `v` lies in the integers of `F_v ⊗_F E`. -/
theorem mem_localIntegers_of_placeOrder (v : Langlands.Global.FinitePlace F)
    (y : (LocalBaseChangeAlgebra F E (.inr v))ˣ) (h : ∀ q, placeOrder E v q y = 0) :
    (y : LocalBaseChangeAlgebra F E (.inr v)) ∈ localIntegers F E v := by
  refine (mem_localIntegers_iff_finiteTensorCoordinates F E v _).mpr fun q => ?_
  have h1 : unitsExponent q.1 (placeCoordinate E v q y) = 1 := by
    have h2 := h q
    simp only [placeOrder, neg_eq_zero] at h2
    exact h2
  have h3 := (unitsExponent_eq_one_iff q.1 _).mp h1
  rw [SetLike.mem_coe, mem_adicCompletionIntegers, ← val_placeCoordinate, h3]

theorem finite_support_placeOrder (z : ∀ v : Langlands.Global.FinitePlace F, (LocalBaseChangeAlgebra F E (.inr v))ˣ)
    (hz : ∀ᶠ v in cofinite, z v = 1) :
    (Function.support fun w : HeightOneSpectrum (𝓞 E) =>
      placeOrder E (w.under (𝓞 F)) ⟨w, liesOver_under w⟩ (z (w.under (𝓞 F)))).Finite := by
  have hS : {v | ¬z v = 1}.Finite := Filter.eventually_cofinite.mp hz
  refine (hS.biUnion fun v _ =>
    (Set.finite_coe_iff (s := {w : HeightOneSpectrum (𝓞 E) | w.asIdeal.LiesOver v.asIdeal})).mp
      (finitePlacesAbove_finite (L := E) v)).subset ?_
  intro w hw
  simp only [Set.mem_iUnion]
  refine ⟨w.under (𝓞 F), ?_, ⟨rfl⟩⟩
  intro h
  apply hw
  dsimp only
  rw [h]
  exact placeOrder_one E _ _

/-- The divisor of a finitely supported family of units of the algebras `F_v ⊗_F E`. -/
def familyDivisor (z : ∀ v : Langlands.Global.FinitePlace F, (LocalBaseChangeAlgebra F E (.inr v))ˣ)
    (hz : ∀ᶠ v in cofinite, z v = 1) : FinitePlaceDivisor E :=
  Finsupp.ofSupportFinite _ (finite_support_placeOrder E z hz)

theorem familyDivisor_apply (z : ∀ v : Langlands.Global.FinitePlace F, (LocalBaseChangeAlgebra F E (.inr v))ˣ)
    (hz : ∀ᶠ v in cofinite, z v = 1) (v : Langlands.Global.FinitePlace F) (q : FinitePlacesAbove E v) :
    familyDivisor E z hz q.1 = placeOrder E v q (z v) := by
  obtain ⟨w, hw⟩ := q
  obtain rfl : w.under (𝓞 F) = v := finitePlacesAbove_under v ⟨w, hw⟩
  rfl

/-- The ideal class of a finitely supported family of units of the algebras `F_v ⊗_F E`. -/
def familyClass (z : ∀ v : Langlands.Global.FinitePlace F, (LocalBaseChangeAlgebra F E (.inr v))ˣ)
    (hz : ∀ᶠ v in cofinite, z v = 1) : ClassGroup (𝓞 E) :=
  ClassGroup.mk E (finiteDivisorFractionalIdeal E (familyDivisor E z hz))

/-- Two finitely supported families with the same ideal class differ, up to a global unit, by
units of order zero at every finite place. -/
theorem exists_placeOrder_eq_zero
    (β z : ∀ v : Langlands.Global.FinitePlace F, (LocalBaseChangeAlgebra F E (.inr v))ˣ)
    (hβ : ∀ᶠ v in cofinite, β v = 1) (hz : ∀ᶠ v in cofinite, z v = 1)
    (h : familyClass E β hβ = familyClass E z hz) :
    ∃ a : Eˣ, ∀ (v : Langlands.Global.FinitePlace F) (q : FinitePlacesAbove E v),
      placeOrder E v q (localUnit E v a * β v * (z v)⁻¹) = 0 := by
  set I := finiteDivisorFractionalIdeal E (familyDivisor E β hβ) with hIdef
  set J := finiteDivisorFractionalIdeal E (familyDivisor E z hz) with hJdef
  have h1 : ClassGroup.mk E (I * J⁻¹) = 1 := by
    rw [map_mul, map_inv, mul_inv_eq_one]
    exact h
  obtain ⟨g, hg⟩ := (ClassGroup.mk_eq_one_iff.mp h1).principal
  have hI : ((I * J⁻¹ : (FractionalIdeal (𝓞 E)⁰ E)ˣ) : FractionalIdeal (𝓞 E)⁰ E) =
      FractionalIdeal.spanSingleton (𝓞 E)⁰ g := by
    apply FractionalIdeal.coeToSubmodule_injective
    dsimp only
    rw [FractionalIdeal.coe_spanSingleton]
    exact hg
  have hg0 : g ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hI
    exact Units.ne_zero _ hI
  have hd : fractionalIdealDivisor E (I * J⁻¹) = familyDivisor E β hβ - familyDivisor E z hz := by
    have h2 := fractionalIdealDivisor_mul E (I * J⁻¹) J
    rw [inv_mul_cancel_right, hIdef, hJdef, fractionalIdealDivisor_finiteDivisorFractionalIdeal,
      fractionalIdealDivisor_finiteDivisorFractionalIdeal] at h2
    exact eq_sub_of_add_eq h2.symm
  refine ⟨(Units.mk0 g hg0)⁻¹, fun v q => ?_⟩
  have h3 := congrArg (fun d : FinitePlaceDivisor E => d q.1) hd
  simp only [fractionalIdealDivisor_apply, Finsupp.sub_apply, hI] at h3
  rw [placeOrder_mul, placeOrder_mul, placeOrder_inv, map_inv, placeOrder_inv, placeOrder_localUnit,
    Units.val_mk0, h3, familyDivisor_apply E β hβ v q, familyDivisor_apply E z hz v q]
  ring

end Field

section Family

variable {n : ℕ} (E : Fin n → Type u) [∀ i, Field (E i)] [∀ i, NumberField (E i)]
  [∀ i, Algebra F (E i)] [∀ i, FiniteDimensional F (E i)]

/-- The local algebra `F_v ⊗_F A` for the product `A` of the fields `E i`, in product form. -/
abbrev LocalAlgebra (v : Langlands.Global.FinitePlace F) : Type u :=
  ∀ i, LocalBaseChangeAlgebra F (E i) (.inr v)

/-- The `i`-th component of a unit of the product local algebra. -/
def component (v : Langlands.Global.FinitePlace F) (i : Fin n) :
    (LocalAlgebra E v)ˣ →* (LocalBaseChangeAlgebra F (E i) (.inr v))ˣ :=
  Units.map (Pi.evalMonoidHom (fun i => LocalBaseChangeAlgebra F (E i) (.inr v)) i)

/-- The units of the product of the fields `E i` inside the product local algebra. -/
def localUnits (v : Langlands.Global.FinitePlace F) : (∀ i, E i)ˣ →* (LocalAlgebra E v)ˣ :=
  Units.map (RingHom.pi fun i => (Algebra.TensorProduct.includeRight :
    E i →ₐ[F] placeCompletion F (.inr v) ⊗[F] E i).toRingHom.comp (Pi.evalRingHom E i)).toMonoidHom

omit [∀ i, NumberField (E i)] [∀ i, FiniteDimensional F (E i)] in
theorem val_localUnits_apply (v : Langlands.Global.FinitePlace F) (a : (∀ i, E i)ˣ) (i : Fin n) :
    (localUnits E v a : LocalAlgebra E v) i =
      (1 : placeCompletion F (.inr v)) ⊗ₜ[F] (a : ∀ i, E i) i :=
  rfl

/-- The units of the product local algebra whose components and inverse components are
integral. -/
def integralUnits (v : Langlands.Global.FinitePlace F) : Subgroup (LocalAlgebra E v)ˣ where
  carrier := {y | ∀ i, (y : LocalAlgebra E v) i ∈ localIntegers F (E i) v ∧
    ((y⁻¹ : (LocalAlgebra E v)ˣ) : LocalAlgebra E v) i ∈ localIntegers F (E i) v}
  one_mem' i := ⟨one_mem _, by simp only [inv_one]; exact one_mem _⟩
  mul_mem' {x y} hx hy i := by
    refine ⟨?_, ?_⟩
    · exact (localIntegers F (E i) v).mul_mem (hx i).1 (hy i).1
    · rw [mul_inv_rev]
      exact (localIntegers F (E i) v).mul_mem (hy i).2 (hx i).2
  inv_mem' {x} hx i := ⟨(hx i).2, by simp only [inv_inv]; exact (hx i).1⟩

omit [∀ i, NumberField (E i)] in
theorem isCompact_integralUnits (v : Langlands.Global.FinitePlace F) :
    IsCompact (integralUnits E v : Set (LocalAlgebra E v)ˣ) := by
  let S : Set (LocalAlgebra E v) :=
    Set.univ.pi fun i => (localIntegers F (E i) v : Set (LocalBaseChangeAlgebra F (E i) (.inr v)))
  have hS : IsCompact S := isCompact_univ_pi fun i => isCompact_localIntegers F (E i) v
  have hS' : IsCompact (MulOpposite.unop ⁻¹' S : Set (LocalAlgebra E v)ᵐᵒᵖ) :=
    MulOpposite.opHomeomorph.symm.isCompact_preimage.mpr hS
  have h := Units.isClosedEmbedding_embedProduct.isCompact_preimage (hS.prod hS')
  convert h using 1
  ext y
  simp only [integralUnits, Subgroup.coe_set_mk, Submonoid.coe_set_mk, Subsemigroup.coe_set_mk,
    Set.mem_ofPred_eq, Set.mem_preimage, Units.embedProduct_apply, Set.mem_prod, S, Set.mem_pi,
    Set.mem_univ, true_implies, MulOpposite.unop_op, SetLike.mem_coe, forall_and]

omit [∀ i, NumberField (E i)] [∀ i, FiniteDimensional F (E i)] in
theorem eventually_component (z : ∀ v : Langlands.Global.FinitePlace F, (LocalAlgebra E v)ˣ)
    (hz : ∀ᶠ v in cofinite, z v = 1) (i : Fin n) :
    ∀ᶠ v in cofinite, component E v i (z v) = 1 :=
  hz.mono fun v h => by rw [h, map_one]

/-- The ideal classes, one in each field `E i`, of a finitely supported family of units of the
product local algebras. -/
def familyClasses (z : ∀ v : Langlands.Global.FinitePlace F, (LocalAlgebra E v)ˣ)
    (hz : ∀ᶠ v in cofinite, z v = 1) : ∀ i, ClassGroup (𝓞 (E i)) :=
  fun i => familyClass (E i) (fun v => component E v i (z v)) (eventually_component E z hz i)

omit [∀ i, FiniteDimensional F (E i)] in
/-- Two finitely supported families with the same ideal classes differ, up to a global unit of
the product of the fields, by integral units at every finite place. -/
theorem exists_mem_integralUnits (β z : ∀ v : Langlands.Global.FinitePlace F, (LocalAlgebra E v)ˣ)
    (hβ : ∀ᶠ v in cofinite, β v = 1) (hz : ∀ᶠ v in cofinite, z v = 1)
    (h : familyClasses E β hβ = familyClasses E z hz) :
    ∃ a : (∀ i, E i)ˣ, ∀ v, localUnits E v a * β v * (z v)⁻¹ ∈ integralUnits E v := by
  choose a ha using fun i => exists_placeOrder_eq_zero (E i) _ _ _ _ (congrFun h i)
  refine ⟨MulEquiv.piUnits.symm a, fun v i => ?_⟩
  have hc : component E v i (localUnits E v (MulEquiv.piUnits.symm a) * β v * (z v)⁻¹) =
      localUnit (E i) v (a i) * component E v i (β v) * (component E v i (z v))⁻¹ := by
    rw [map_mul, map_mul, map_inv]
    congr 2
  have h1 := mem_localIntegers_of_placeOrder (E i) v _ fun q => hc ▸ ha i v q
  have h2 := mem_localIntegers_of_placeOrder (E i) v
    (component E v i (localUnits E v (MulEquiv.piUnits.symm a) * β v * (z v)⁻¹)⁻¹)
    fun q => by rw [map_inv, placeOrder_inv, hc, ha i v q, neg_zero]
  exact ⟨h1, h2⟩

end Family

end Langlands.Stabilization.Geometric.Descent.InducedClassNumber
