import Langlands.AlgebraicGeometry.NormalizationModuli.TraceBound
import Langlands.GroupScheme.Dilatation.CoordinateAlgebra
import Mathlib.Algebra.Category.Ring.Constructions
import Mathlib.Tactic.Algebraize

/-! # Recovering a bounded extension from its numerator ideal -/

noncomputable section
open Langlands.GroupScheme.Dilatation Module
open scoped nonZeroDivisors

namespace Langlands.AlgebraicGeometry.NormalizationModuli

variable {B C D : Type*} [CommRing B] [CommRing C] [CommRing D]

/-- An injective algebra extension with regular denominator `d`, bounded by
one division by `d`, and having numerator ideal `I`. -/
structure IsBounded (f : B →+* C) (d : B) (I : Ideal B) : Prop where
  injective : Function.Injective f
  regular : IsLeftRegular (f d)
  bound : ∀ c : C, f d * c ∈ Set.range f
  numerators : numeratorIdeal f d = I

namespace IsBounded

variable {f : B →+* C} {d : B} {I : Ideal B}

theorem mem (h : IsBounded f d I) : d ∈ I :=
  h.numerators ▸ mem_numeratorIdeal_self f d

theorem sq (h : IsBounded f d I) : I ^ 2 = Ideal.span {d} * I := by
  rw [← h.numerators, numeratorIdeal_sq f h.injective d h.bound]

theorem existsUnique_lift (h : IsBounded f d I) (g : B →+* D) (hd : IsLeftRegular (g d)) :
    (∃! φ : C →+* D, φ.comp f = g) ↔ I ≤ numeratorIdeal g d := by
  rw [existsUnique_lift_iff f h.injective g d h.bound hd, h.numerators]

theorem existsUnique_equiv {g : B →+* D} (h : IsBounded f d I) (h' : IsBounded g d I) :
    ∃! e : C ≃+* D, e.toRingHom.comp f = g := by
  obtain ⟨φ, hφ, hu⟩ := (h.existsUnique_lift g h'.regular).mpr h'.numerators.ge
  obtain ⟨ψ, hψ, -⟩ := (h'.existsUnique_lift f h.regular).mpr h.numerators.ge
  have a : ψ.comp φ = RingHom.id C := by
    apply ((h.existsUnique_lift f h.regular).mpr h.numerators.ge).unique
    · rw [RingHom.comp_assoc, hφ, hψ]
    · rfl
  have b : φ.comp ψ = RingHom.id D := by
    apply ((h'.existsUnique_lift g h'.regular).mpr h'.numerators.ge).unique
    · rw [RingHom.comp_assoc, hψ, hφ]
    · rfl
  let e : C ≃+* D :=
    { φ with
      invFun := ψ
      left_inv := fun x => DFunLike.congr_fun a x
      right_inv := fun y => DFunLike.congr_fun b y }
  refine ⟨e, hφ, fun e' he' => ?_⟩
  exact RingEquiv.ext fun x => DFunLike.congr_fun (hu e'.toRingHom he') x

/-- Multiplication by the common denominator identifies the extension with
its numerator ideal as a module over the original algebra. -/
theorem exists_linearEquiv [Algebra B C] (h : IsBounded (algebraMap B C) d I) :
    ∃ e : C ≃ₗ[B] I, ∀ c, algebraMap B C (e c) = algebraMap B C d * c := by
  let u := Algebra.linearMap B C
  let v := (LinearEquiv.ofInjective u h.injective).symm.toLinearMap ∘ₗ
    (Algebra.lmul B C (algebraMap B C d)).codRestrict (LinearMap.range u) h.bound
  have hv (c : C) : algebraMap B C (v c) = algebraMap B C d * c :=
    LinearEquiv.ofInjective_symm_apply u (h := h.injective) ⟨_, h.bound c⟩
  have hvI (c : C) : v c ∈ I := by
    rw [← h.numerators]
    exact mem_numeratorIdeal.mpr ⟨c, hv c⟩
  have bij : Function.Bijective (v.codRestrict I hvI) := by
    constructor
    · intro c c' hcc
      apply h.regular
      dsimp only
      rw [← hv, ← hv]
      exact congrArg (algebraMap B C) (congrArg Subtype.val hcc)
    · intro b
      have hb := h.numerators.ge b.property
      obtain ⟨c, hc⟩ := mem_numeratorIdeal.mp hb
      exact ⟨c, Subtype.ext (h.injective ((hv c).trans hc.symm))⟩
  exact ⟨LinearEquiv.ofBijective _ bij, hv⟩

/-- Finiteness follows directly from finite generation of the numerator ideal. -/
theorem finite [Algebra B C] (h : IsBounded (algebraMap B C) d I) (hI : I.FG) :
    Module.Finite B C := by
  obtain ⟨e, -⟩ := h.exists_linearEquiv
  let : Module.Finite B I := Module.Finite.iff_fg.mpr hI
  exact Module.Finite.of_surjective e.symm.toLinearMap e.symm.surjective

end IsBounded

/-- In the blow-up chart every element needs only a single denominator
when `I` contains `d` and `I² ≤ d I`. -/
theorem exists_numerator_of_mem {d : B} {I : Ideal B} (hd : d ∈ I)
    (hI : I ^ 2 ≤ Ideal.span {d} * I) {x : Localization.Away d}
    (hx : x ∈ coordinateAlgebra d I) :
    ∃ b ∈ I, algebraMap B (Localization.Away d) b = algebraMap B (Localization.Away d) d * x := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨b, hb, rfl⟩ := hx
    exact ⟨b, hb, (mul_divided d b).symm⟩
  | algebraMap a => exact ⟨d * a, I.mul_mem_right _ hd, map_mul _ _ _⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha, ea⟩ := hx
    obtain ⟨b, hb, eb⟩ := hy
    exact ⟨a+b, I.add_mem ha hb, by rw [map_add, ea, eb, mul_add]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨a, ha, ea⟩ := hx
    obtain ⟨b, hb, eb⟩ := hy
    rw [sq] at hI
    obtain ⟨c, hc, ec⟩ := Ideal.mem_span_singleton_mul.mp (hI (Ideal.mul_mem_mul ha hb))
    refine ⟨c, hc, ?_⟩
    apply (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away d) d).isRegular.left
    dsimp only
    rw [← map_mul, ec, map_mul, ea, eb]
    ac_rfl

/-- The affine chart `B[I/d]` realizes the prescribed ideal. -/
theorem isBounded_coordinateAlgebra {d : B} {I : Ideal B} (hd : d ∈ B⁰) (hdI : d ∈ I)
    (hI : I ^ 2 ≤ Ideal.span {d} * I) :
    IsBounded (algebraMap B (coordinateAlgebra d I)) d I := by
  have hj : Function.Injective (algebraMap B (Localization.Away d)) :=
    IsLocalization.injective _ (Submonoid.powers_le.mpr hd)
  refine ⟨fun a b e => hj (congrArg Subtype.val e), ?_, ?_, ?_⟩
  · intro a b e
    apply Subtype.ext
    exact (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away d) d).isRegular.left
      (congrArg Subtype.val e)
  · intro x
    obtain ⟨b, -, hb⟩ := exists_numerator_of_mem hdI hI x.property
    exact ⟨b, Subtype.ext hb⟩
  · refine le_antisymm (fun a ha => ?_) (Ideal.map_le_iff_le_comap.mp (ideal_map_le_span d I))
    obtain ⟨x, hx⟩ := mem_numeratorIdeal.mp ha
    obtain ⟨b, hb, e⟩ := exists_numerator_of_mem hdI hI x.property
    have hab : a = b := hj ((congrArg Subtype.val hx).trans e.symm)
    exact hab.symm ▸ hb

section BaseChange

variable {B' C' : Type*} [CommRing B'] [CommRing C']
    [Algebra B C] [Algebra B B'] [Algebra C C'] [Algebra B' C'] [Algebra B C']
    [IsScalarTower B B' C'] [IsScalarTower B C C'] [sq : Algebra.IsPushout B B' C C']
    {d : B} {I : Ideal B}

/-- After base change every product by the denominator still has a numerator
in the extended ideal. No flatness assumption on the base change is needed. -/
theorem IsBounded.baseChange_bound (h : IsBounded (algebraMap B C) d I) (x : C') :
    ∃ b ∈ I.map (algebraMap B B'), algebraMap B' C' b =
      algebraMap B' C' (algebraMap B B' d) * x := by
  induction x using sq.out.inductionOn with
  | tmul c =>
    obtain ⟨b, hb⟩ := h.bound c
    have hm : b ∈ I := h.numerators.le (mem_numeratorIdeal.mpr ⟨c, hb⟩)
    refine ⟨algebraMap B B' b, Ideal.mem_map_of_mem _ hm, ?_⟩
    change algebraMap B' C' (algebraMap B B' b) = _ * algebraMap C C' c
    rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply,
      IsScalarTower.algebraMap_apply B C C' b, hb, map_mul, ← IsScalarTower.algebraMap_apply]
  | smul s x hx =>
    obtain ⟨b, hb, eq⟩ := hx
    exact ⟨s * b, Ideal.mul_mem_left _ s hb, by rw [map_mul, eq, Algebra.smul_def, mul_left_comm]⟩
  | add x y hx hy =>
    obtain ⟨a, ha, ea⟩ := hx
    obtain ⟨b, hb, eb⟩ := hy
    exact ⟨a + b, Ideal.add_mem _ ha hb, by rw [map_add, ea, eb, mul_add]⟩

/-- A regular image of the denominator in the new base suffices to keep the
base-changed structure map injective. -/
theorem IsBounded.baseChange_injective (h : IsBounded (algebraMap B C) d I)
    (hd : IsLeftRegular (algebraMap B B' d)) : Function.Injective (algebraMap B' C') := by
  obtain ⟨e, he⟩ := h.exists_linearEquiv
  let v := (Algebra.linearMap B B') ∘ₗ I.subtype ∘ₗ e.toLinearMap
  let u : C' →ₗ[B'] B' := sq.out.lift v
  have hv : v 1 = algebraMap B B' d := by
    change algebraMap B B' ↑(e 1) = _
    rw [h.injective (show algebraMap B C ↑(e 1) = algebraMap B C d by rw [he, mul_one])]
  have hu (a : B') : u (algebraMap B' C' a) = algebraMap B B' d * a := by
    have h1 : u 1 = v 1 := by
      simpa using sq.out.lift_eq v (1 : C)
    rw [Algebra.algebraMap_eq_smul_one, map_smul, h1, hv, smul_eq_mul, mul_comm]
  intro x y eq
  apply hd
  dsimp only
  rw [← hu, ← hu, eq]

/-- Numerator ideals extend along any pushout preserving regularity on the
base. No assumption on the regularity of the image in `C'` is required here. -/
theorem IsBounded.baseChange_numerators (h : IsBounded (algebraMap B C) d I)
    (hd : IsLeftRegular (algebraMap B B' d)) :
    numeratorIdeal (algebraMap B' C') (algebraMap B B' d) = I.map (algebraMap B B') := by
  refine le_antisymm (fun a ha => ?_) (Ideal.map_le_iff_le_comap.mpr fun b hb => ?_)
  · obtain ⟨x, hx⟩ := mem_numeratorIdeal.mp ha
    obtain ⟨b, hb, he⟩ := h.baseChange_bound (B' := B') x
    have hab := h.baseChange_injective (C' := C') hd (hx.trans he.symm)
    exact hab.symm ▸ hb
  · obtain ⟨x, hx⟩ := mem_numeratorIdeal.mp (h.numerators.ge hb)
    change algebraMap B B' b ∈ numeratorIdeal (algebraMap B' C') (algebraMap B B' d)
    rw [mem_numeratorIdeal]
    refine ⟨algebraMap C C' x, ?_⟩
    rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply,
      IsScalarTower.algebraMap_apply B C C' b, hx, map_mul, ← IsScalarTower.algebraMap_apply]

end BaseChange

open CategoryTheory

universe u

/-- A pushout of coordinate rings preserves the numerator description. The
last conclusion needs regularity in the new extension as well. -/
theorem IsBounded.pushout {B C B' C' : CommRingCat.{u}}
    {f : B ⟶ C} {g : B ⟶ B'} {a : C ⟶ C'} {b : B' ⟶ C'}
    {d : B} {I : Ideal B} (h : IsBounded f.hom d I)
    (sq : IsPushout f g a b) (hd : IsLeftRegular (g.hom d)) :
    Function.Injective b.hom ∧
    numeratorIdeal b.hom (g.hom d) = I.map g.hom ∧
    (IsLeftRegular (b.hom (g.hom d)) → IsBounded b.hom (g.hom d) (I.map g.hom)) := by
  algebraize [f.hom, g.hom, a.hom, b.hom, a.hom.comp f.hom]
  let : IsScalarTower B C C' := IsScalarTower.of_algebraMap_eq' rfl
  let : IsScalarTower B B' C' := IsScalarTower.of_algebraMap_eq' (congrArg CommRingCat.Hom.hom sq.w)
  let : Algebra.IsPushout B B' C C' := CommRingCat.isPushout_iff_isPushout.mp sq.flip
  change IsBounded (algebraMap B C) d I at h
  have hi := h.baseChange_injective (B' := B') (C' := C') hd
  have he := h.baseChange_numerators (B' := B') (C' := C') hd
  refine ⟨hi, he, fun hr => ⟨hi, hr, fun x => ?_, he⟩⟩
  obtain ⟨y, -, hy⟩ := h.baseChange_bound (B' := B') x
  exact ⟨y, hy⟩

end Langlands.AlgebraicGeometry.NormalizationModuli
