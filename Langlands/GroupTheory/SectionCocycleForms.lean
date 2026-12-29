import Langlands.GroupTheory.CocycleSplittingCharacters
import Langlands.GroupTheory.SectionTransfer

/-! # Descent of dual cocycles through an abelian kernel pushout -/

noncomputable section

universe u v

open CategoryTheory
open scoped MonoidalCategory TensorProduct

namespace Langlands.GroupExtensionPushout.Section

open NormalizedTwoCocycle NormalizedTwoCocycle.SplittingModule Tate

set_option backward.isDefEq.respectTransparency false
attribute [-instance] ULift.module ULift.smulLeft ULift.distribSMul ULift.distribMulAction
    ULift.smulZeroClass ULift.mulAction ULift.smulWithZero ULift.mulActionWithZero

variable {W : Type v} {G A : Type u} [Group W] [Group G] [CommGroup A]
    [MulDistribMulAction G A] {q : W →* G} (s : Section q) (r : q.ker →* A)
    (hr : ∀ (x : W) (n : q.ker), r (conjugateKernel q x n) = q x • r n)

lemma toMonoidHom_surjective (hs : Function.Surjective r) :
    Function.Surjective (s.toMonoidHom r hr) := by
  intro x
  obtain ⟨n, hn⟩ := hs x.left
  refine ⟨n.val * s x.right, ?_⟩
  rw [map_mul, s.toMonoidHom_kernel, hn]
  have he : s.toMonoidHom r hr (s x.right) = Extension.sectionMap (s.cocycle r hr) x.right := by
    have h : s.kernelPart (s x.right) = 1 := by
      apply Subtype.ext
      simp [kernelPart]
    apply Extension.ext
    · change r (s.kernelPart (s x.right)) = 1
      rw [h, r.map_one]
    · exact s.map_apply _
  rw [he, Extension.inl_mul_sectionMap]

lemma ker_toMonoidHom (w : W) (hw : s.toMonoidHom r hr w = 1) :
    ∃ n : q.ker, n.val = w ∧ r n = 1 := by
  have hq : q w = 1 := congrArg Extension.right hw
  let n : q.ker := ⟨w, hq⟩
  refine ⟨n, rfl, ?_⟩
  change s.toMonoidHom r hr n = 1 at hw
  rw [s.toMonoidHom_kernel] at hw
  exact congrArg Extension.left hw

variable [Fintype G] (D : Rep.{u} Scalars.{u} G) {B : Type u} [AddCommGroup B]
    [Module Scalars.{u} B]

local notation "V" => (splitting (s.cocycle r hr) ⊗ D : Rep _ G)
local notation "U" => (coefficientRepresentation G A ⊗ D : Rep _ G)

omit [Fintype G] in
/-- A cocycle trivial on the kernel of the pushout map descends to the extension. -/
lemma exists_pushout_cocycle (hs : Function.Surjective r) (z : W → D →ₗ[Scalars.{u}] B)
    (hz : ∀ x y d, z (x * y) d = z x d + z y (D.ρ (q x)⁻¹ d))
    (hk : ∀ n : q.ker, r n = 1 → z n = 0) :
    ∃ t : (s.cocycle r hr).Extension → D →ₗ[Scalars.{u}] B,
      (∀ x y d, t (x * y) d = t x d + t y (D.ρ x.right⁻¹ d)) ∧
        ∀ w, t (s.toMonoidHom r hr w) = z w := by
  let p := s.toMonoidHom r hr
  obtain ⟨j, hj⟩ := (s.toMonoidHom_surjective r hr hs).hasRightInverse
  have he (x y : W) (h : p x = p y) : z x = z y := by
    obtain ⟨n, hn, h₀⟩ := s.ker_toMonoidHom r hr (y⁻¹ * x) (by
      change p (y⁻¹ * x) = 1
      rw [map_mul, map_inv, h, inv_mul_cancel])
    have he : x = y * n.val := by rw [hn, mul_inv_cancel_left]
    apply LinearMap.ext
    intro d
    rw [he, hz, hk n h₀, LinearMap.zero_apply, add_zero]
  have ht (w : W) : z (j (p w)) = z w := he _ _ (hj (p w))
  refine ⟨z ∘ j, ?_, ht⟩
  intro x y d
  obtain ⟨x, rfl⟩ := s.toMonoidHom_surjective r hr hs x
  obtain ⟨y, rfl⟩ := s.toMonoidHom_surjective r hr hs y
  change z (j (p x * p y)) d = z (j (p x)) d + z (j (p y)) (D.ρ (q x)⁻¹ d)
  rw [← map_mul, ht, ht, ht, hz]

/-- The linear form of a dual cocycle on the original group, under the
Tate class hypothesis on the section cocycle. -/
theorem existsUnique_section_form [Module.Free Scalars.{u} D] (hs : Function.Surjective r)
    (hc : IsTateClass (coefficientRepresentation G A) (cohomologyClass (s.cocycle r hr)))
    (z : W → D →ₗ[Scalars.{u}] B)
    (hz : ∀ x y d, z (x * y) d = z x d + z y (D.ρ (q x)⁻¹ d))
    (hk : ∀ n : q.ker, r n = 1 → z n = 0) :
    ∃! f : (V).ρ.invariants →ₗ[Scalars.{u}] B,
      ∀ w d, f (normSymbol (s.cocycle r hr) D (s.toMonoidHom r hr w) d) = z w d := by
  obtain ⟨t, ht, he⟩ := s.exists_pushout_cocycle r hr D hs z hz hk
  obtain ⟨f, hf, hu⟩ := existsUnique_normSymbol_lift (s.cocycle r hr) D hc t ht
  refine ⟨f, fun w d => (hf _ d).trans (LinearMap.congr_fun (he w) d), ?_⟩
  intro l hl
  apply hu
  intro x d
  obtain ⟨w, rfl⟩ := s.toMonoidHom_surjective r hr hs x
  rw [he, hl]

attribute [local instance] abelianizationCoefficientModule

/-- Sum the section factors evaluated on translates of a lattice vector. -/
def factorSum (φ : U →ₗ[Scalars.{u}] B) (w : W) : D →ₗ[Scalars.{u}] B :=
  ∑ g : G, φ.comp ((TensorProduct.mk Scalars.{u} (Additive A) D
    (Additive.ofMul (r (s.factor g w)))).comp (D.ρ g))

lemma factorSum_apply (φ : U →ₗ[Scalars.{u}] B) (w : W) (d : D) :
    s.factorSum r D φ w d =
      ∑ g : G, φ (Additive.ofMul (r (s.factor g w)) ⊗ₜ[Scalars.{u}] D.ρ g d) := by
  rw [factorSum, LinearMap.sum_apply]
  rfl

include hr in
lemma factorSum_eq (φ : U →ₗ[Scalars.{u}] B) (w : W) (d : D) :
    s.factorSum r D φ w d = formOfTensor (s.cocycle r hr) D φ
      (normSymbol (s.cocycle r hr) D (s.toMonoidHom r hr w) d) := by
  rw [factorSum_apply, formOfTensor_normSymbol]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [s.factor_eq, map_mul, hr, s.map_apply]
  rfl

include hr in
lemma factorSum_mul (φ : U →ₗ[Scalars.{u}] B) (x y : W) (d : D) :
    s.factorSum r D φ (x * y) d =
      s.factorSum r D φ x d + s.factorSum r D φ y (D.ρ (q x)⁻¹ d) := by
  simp only [s.factorSum_eq r hr D, map_mul, normSymbol_mul, map_add]
  rfl

include hr in
lemma factorSum_kernel (φ : U →ₗ[Scalars.{u}] B) (n : q.ker) (d : D) :
    s.factorSum r D φ n d = φ ((U).ρ.norm (Additive.ofMul (r n) ⊗ₜ[Scalars.{u}] d)) := by
  rw [s.factorSum_eq r hr D, s.toMonoidHom_kernel, normSymbol_inl]
  exact restrictForm_formOfTensor (s.cocycle r hr) D φ
    (normToInvariants U (Additive.ofMul (r n) ⊗ₜ[Scalars.{u}] d))

variable [Module.Free Scalars.{u} D] [DivisibleBy B ℤ]

/-- The character determined by a cocycle is characterized by the section
formula up to coboundary, for every extension of the character. -/
theorem existsUnique_factorSum_character (hs : Function.Surjective r)
    (hc : IsTateClass (coefficientRepresentation G A) (cohomologyClass (s.cocycle r hr)))
    (z : W → D →ₗ[Scalars.{u}] B)
    (hz : ∀ x y d, z (x * y) d = z x d + z y (D.ρ (q x)⁻¹ d))
    (hk : ∀ n : q.ker, r n = 1 → z n = 0) :
    ∃! χ : (U).ρ.invariants →ₗ[Scalars.{u}] B,
      ∀ φ : U →ₗ[Scalars.{u}] B, (∀ t : (U).ρ.invariants, χ t = φ t.val) ↔
        ∃ b : D →ₗ[Scalars.{u}] B, ∀ w d,
          z w d - s.factorSum r D φ w d = b (D.ρ (q w)⁻¹ d) - b d := by
  obtain ⟨f, hf, -⟩ := s.existsUnique_section_form r hr D hs hc z hz hk
  let χ := restrictForm (s.cocycle r hr) D f
  have hχ (φ : U →ₗ[Scalars.{u}] B) :
      (∀ t : (U).ρ.invariants, χ t = φ t.val) ↔
        ∃ b : D →ₗ[Scalars.{u}] B, ∀ w d,
          z w d - s.factorSum r D φ w d = b (D.ρ (q w)⁻¹ d) - b d := by
    have he : (∀ t : (U).ρ.invariants, χ t = φ t.val) ↔
        χ = restrictForm (s.cocycle r hr) D (formOfTensor _ D φ) := by
      rw [LinearMap.ext_iff]
      simp only [restrictForm_formOfTensor]
    rw [he, show χ = restrictForm (s.cocycle r hr) D f from rfl, restrictForm_eq_iff _ D hc]
    apply exists_congr
    intro b
    constructor
    · intro h w d
      rw [s.factorSum_eq r hr D, ← hf w d]
      exact h (s.toMonoidHom r hr w) d
    · intro h x d
      obtain ⟨w, rfl⟩ := s.toMonoidHom_surjective r hr hs x
      rw [hf, ← s.factorSum_eq r hr D]
      exact h w d
  refine ⟨χ, hχ, ?_⟩
  intro ψ hψ
  obtain ⟨φ, hφ⟩ := exists_restrictForm (s.cocycle r hr) D ψ
  have hp (t : (U).ρ.invariants) : ψ t = φ t.val := by
    rw [← hφ, restrictForm_formOfTensor]
  have ht := (hχ φ).mpr ((hψ φ).mp hp)
  exact LinearMap.ext fun t => (hp t).trans (ht t).symm

end Langlands.GroupExtensionPushout.Section
