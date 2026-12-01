import Langlands.Cohomology.InverseLimit.Statement
import Langlands.Cohomology.DivisibleSystem.HomSurjective
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# Inverse limits of short exact sequences with Mittag-Leffler kernel

EGA III.0, Proposition 13.2.2, for towers indexed by `ℕ`: if `0 ⟶ A ⟶ B ⟶ C ⟶ 0` is a short
exact sequence of inverse systems of modules indexed by `ℕᵒᵖ` and `A` satisfies the
Mittag-Leffler condition, then `0 ⟶ lim A ⟶ lim B ⟶ lim C ⟶ 0` is short exact. This proves
`MittagLefflerShortExactLimitStatement`.

* `limitMk`, `limit_π_limitMk`: the element of `lim F` with prescribed compatible projections.
* `fiber`: for a morphism `g : B ⟶ C` and a compatible family `y` of `C`, the inverse system of
  the fibres `g⁻¹(y n)`.
* `isMittagLeffler_fiber`: when the kernel system is Mittag-Leffler and each `g` is surjective,
  the fibre system is Mittag-Leffler.
* `mittagLefflerShortExactLimitStatement`: the statement itself.
-/

noncomputable section

namespace Langlands.Cohomology

open CategoryTheory CategoryTheory.Limits Opposite

universe u v

namespace MittagLefflerLimit

variable {R : Type u} [Ring R]

section LimitElements

variable (F : ℕᵒᵖ ⥤ ModuleCat.{v} R)

/-- The element of `lim F` whose projections are the given compatible family. -/
def limitMk (s : (F ⋙ forget (ModuleCat.{v} R)).sections) : (limit F : ModuleCat.{v} R) :=
  (Types.isLimitEquivSections (isLimitOfPreserves (forget (ModuleCat.{v} R))
    (limit.isLimit F))).symm s

lemma limit_π_limitMk (s : (F ⋙ forget (ModuleCat.{v} R)).sections) (j : ℕᵒᵖ) :
    limit.π F j (limitMk F s) = s.1 j :=
  Types.isLimitEquivSections_symm_apply
    (isLimitOfPreserves (forget (ModuleCat.{v} R)) (limit.isLimit F)) s j

/-- The compatible family of projections of an element of `lim F`. -/
def limitSection (x : (limit F : ModuleCat.{v} R)) : (F ⋙ forget (ModuleCat.{v} R)).sections :=
  ⟨fun j => limit.π F j x, fun {i j} f => by
    change F.map f (limit.π F i x) = limit.π F j x
    rw [← CategoryTheory.comp_apply, limit.w]⟩

end LimitElements

section Fiber

variable {B C : ℕᵒᵖ ⥤ ModuleCat.{v} R} (g : B ⟶ C) (y : (C ⋙ forget (ModuleCat.{v} R)).sections)

/-- The inverse system of the fibres `g⁻¹(y n) ⊆ B n` of `g : B ⟶ C` over a compatible family
`y` of elements of `C`. -/
def fiber : ℕᵒᵖ ⥤ Type v where
  obj n := {b : B.obj n // g.app n b = y.1 n}
  map {i j} f := ↾(fun b => ⟨B.map f b.1, by
    rw [NatTrans.naturality_apply, b.2]
    exact y.2 f⟩)
  map_id i := ConcreteCategory.hom_ext _ _ fun b => Subtype.ext (by
    change B.map (𝟙 i) b.1 = b.1
    simp)
  map_comp f f' := ConcreteCategory.hom_ext _ _ fun b => Subtype.ext (by
    change B.map (f ≫ f') b.1 = B.map f' (B.map f b.1)
    simp)

lemma fiber_map_val {i j : ℕᵒᵖ} (f : i ⟶ j) (b : (fiber g y).obj i) :
    ((fiber g y).map f b).1 = B.map f b.1 :=
  rfl

end Fiber

section MittagLeffler

variable (S : ShortComplex (ℕᵒᵖ ⥤ ModuleCat.{v} R)) (hS : S.ShortExact)

include hS

lemma shortExact_app (n : ℕᵒᵖ) :
    (S.map ((evaluation ℕᵒᵖ (ModuleCat.{v} R)).obj n)).ShortExact :=
  hS.map_of_exact _

lemma surjective_g_app (n : ℕᵒᵖ) : Function.Surjective (S.g.app n) :=
  (shortExact_app S hS n).moduleCat_surjective_g

lemma injective_f_app (n : ℕᵒᵖ) : Function.Injective (S.f.app n) :=
  (shortExact_app S hS n).moduleCat_injective_f

lemma exists_f_app_eq (n : ℕᵒᵖ) (b : S.X₂.obj n) (hb : S.g.app n b = 0) :
    ∃ a, S.f.app n a = b :=
  (ShortComplex.moduleCat_exact_iff _).1 (shortExact_app S hS n).exact b hb

/-- The fibres of `S.g` over a compatible family form a Mittag-Leffler system when the kernel
system `S.X₁` is Mittag-Leffler: the image of a fibre is a translate of the image of the kernel
system. -/
lemma isMittagLeffler_fiber (hA : (S.X₁ ⋙ forget (ModuleCat.{v} R)).IsMittagLeffler)
    (y : (S.X₃ ⋙ forget (ModuleCat.{v} R)).sections) :
    (fiber S.g y).IsMittagLeffler := by
  intro j
  obtain ⟨i, f, hf⟩ := hA j
  refine ⟨i, f, fun k g' => ?_⟩
  obtain ⟨m, h₁, h₂, -⟩ := IsCofilteredOrEmpty.cone_objs k i
  obtain ⟨m', h, hh⟩ := IsCofilteredOrEmpty.cone_maps (h₁ ≫ g') (h₂ ≫ f)
  rintro _ ⟨a, rfl⟩
  obtain ⟨b, hb⟩ := surjective_g_app S hS m' (y.1 m')
  let φ : m' ⟶ i := h ≫ h₂
  have hc : S.g.app i (a.1 - S.X₂.map φ b) = 0 := by
    rw [map_sub, NatTrans.naturality_apply, hb, a.2]
    have := y.2 φ
    change S.X₃.map φ (y.1 m') = y.1 i at this
    rw [this, sub_self]
  obtain ⟨α, hα⟩ := exists_f_app_eq S hS i _ hc
  obtain ⟨α', hα'⟩ := hf (φ ≫ f) ⟨α, rfl⟩
  change S.X₁.map (φ ≫ f) α' = S.X₁.map f α at hα'
  have h0 : S.g.app m' (S.f.app m' α') = 0 :=
    (S.map ((evaluation ℕᵒᵖ (ModuleCat.{v} R)).obj m')).zero_apply α'
  have hb' : S.g.app m' (b + S.f.app m' α') = y.1 m' := by
    rw [map_add, hb, h0, add_zero]
  let a' : (fiber S.g y).obj m' := ⟨b + S.f.app m' α', hb'⟩
  refine ⟨(fiber S.g y).map (h ≫ h₁) a', Subtype.ext ?_⟩
  rw [fiber_map_val, fiber_map_val, ← CategoryTheory.comp_apply, ← Functor.map_comp,
    Category.assoc, hh, ← Category.assoc]
  change S.X₂.map (φ ≫ f) (b + S.f.app m' α') = _
  rw [map_add, ← NatTrans.naturality_apply, hα', NatTrans.naturality_apply, hα, map_sub,
    ← CategoryTheory.comp_apply, ← Functor.map_comp]
  abel

/-- Under the Mittag-Leffler condition on the kernel system, every compatible family of `S.X₃`
lifts to a compatible family of `S.X₂`. -/
lemma exists_section_lift (hA : (S.X₁ ⋙ forget (ModuleCat.{v} R)).IsMittagLeffler)
    (y : (S.X₃ ⋙ forget (ModuleCat.{v} R)).sections) :
    ∃ b : (S.X₂ ⋙ forget (ModuleCat.{v} R)).sections, ∀ j, S.g.app j (b.1 j) = y.1 j := by
  have hP := isMittagLeffler_fiber S hS hA y
  have : ∀ j, Nonempty ((fiber S.g y).obj j) := fun j =>
    let ⟨b, hb⟩ := surjective_g_app S hS j (y.1 j)
    ⟨⟨b, hb⟩⟩
  have hE : ∀ k : ℕ, Function.Surjective
      ((fiber S.g y).toEventualRanges.map (homOfLE (Nat.le_succ k)).op) :=
    fun k => (fiber S.g y).surjective_toEventualRanges hP _
  obtain ⟨e₀⟩ := (fiber S.g y).toEventualRanges_nonempty hP (op 0)
  obtain ⟨s, hs, -⟩ := exists_mem_sections_of_surjective_map hE 0 e₀
  let s' := (fiber S.g y).toEventualRangesSectionsEquiv ⟨s, hs⟩
  refine ⟨⟨fun j => (s'.1 j).1, fun {i j} f => ?_⟩, fun j => (s'.1 j).2⟩
  exact congrArg Subtype.val (s'.2 f)

end MittagLeffler

/-- EGA III.0, Proposition 13.2.2, for towers indexed by `ℕ`: the inverse limit of a short exact
sequence of inverse systems of modules whose kernel system is Mittag-Leffler is short exact. -/
theorem mittagLefflerShortExactLimitStatement (R : Type u) [Ring R] :
    MittagLefflerShortExactLimitStatement.{u, v} R := by
  intro S hS hA
  have hπ : ∀ {F G : ℕᵒᵖ ⥤ ModuleCat.{v} R} (α : F ⟶ G) (x : (limit F : ModuleCat.{v} R))
      (j : ℕᵒᵖ),
      limit.π G j (lim.map α x) = α.app j (limit.π F j x) := by
    intro F G α x j
    rw [← CategoryTheory.comp_apply, lim_map, limMap_π, CategoryTheory.comp_apply]
  refine
    { exact := ?_
      mono_f := ?_
      epi_g := ?_ }
  · rw [ShortComplex.moduleCat_exact_iff]
    intro x hx
    have hx' : ∀ j, S.g.app j (limit.π S.X₂ j x) = 0 := fun j => by
      rw [← hπ, show (lim.map S.g) x = 0 from hx, map_zero]
    choose a ha using fun j => exists_f_app_eq S hS j _ (hx' j)
    let a' : (S.X₁ ⋙ forget (ModuleCat.{v} R)).sections :=
      ⟨a, fun {i j} f => by
        apply injective_f_app S hS j
        change S.f.app j (S.X₁.map f (a i)) = S.f.app j (a j)
        rw [NatTrans.naturality_apply, ha, ha, ← CategoryTheory.comp_apply, limit.w]⟩
    refine ⟨limitMk S.X₁ a', Concrete.limit_ext _ _ _ fun j => ?_⟩
    change limit.π S.X₂ j (lim.map S.f (limitMk S.X₁ a')) = _
    rw [hπ, limit_π_limitMk]
    exact ha j
  · rw [ModuleCat.mono_iff_injective, injective_iff_map_eq_zero]
    intro x hx
    refine Concrete.limit_ext _ _ _ fun j => ?_
    apply injective_f_app S hS j
    change S.f.app j (limit.π S.X₁ j x) = S.f.app j (limit.π S.X₁ j 0)
    rw [← hπ, show (lim.map S.f) x = 0 from hx, map_zero, map_zero, map_zero]
  · rw [ModuleCat.epi_iff_surjective]
    intro y
    obtain ⟨b, hb⟩ := exists_section_lift S hS hA (limitSection S.X₃ y)
    refine ⟨limitMk S.X₂ b, Concrete.limit_ext _ _ _ fun j => ?_⟩
    change limit.π S.X₃ j (lim.map S.g (limitMk S.X₂ b)) = _
    rw [hπ, limit_π_limitMk]
    exact hb j

end MittagLefflerLimit

end Langlands.Cohomology
