import Langlands.Representation.CuspidalInduction.Statement

/-! Compact induction in the coordinates of p. 38. Here the functions are
on left cosets up to covariance. There is no additional smoothness premise
on a function. The finite sum of translates supplies a smooth inverse. -/
noncomputable section
namespace CuspidalInduction.LeftModel
universe uk
variable {κ : Type uk} [Field κ]
open Langlands Langlands.Induction
variable {G W : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup W] [Module κ W] (H : Subgroup G) (ho : IsOpen (H : Set G))
    (σ : Representation κ H W)

def space : Submodule κ (G → W) where
  carrier := {f | (∀ g : G, ∀ h : H, f (g*h.val) = σ h⁻¹ (f g)) ∧
    ((QuotientGroup.mk : G → G ⧸ H) '' Function.support f).Finite}
  zero_mem' := by simp
  add_mem' := by
    rintro f g ⟨hf,sf⟩ ⟨hg,sg⟩
    refine ⟨fun a h => by simp only [Pi.add_apply,hf,hg,map_add],(sf.union sg).subset ?_⟩
    rintro _ ⟨x,hx,rfl⟩
    by_cases h : f x = 0
    · exact Or.inr ⟨x,fun e => hx (by simp [h,e]),rfl⟩
    exact Or.inl ⟨x,h,rfl⟩
  smul_mem' := by
    rintro a f ⟨hf,sf⟩
    refine ⟨fun g h => by simp only [Pi.smul_apply,hf,map_smul],sf.subset ?_⟩
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨x,fun e => hx (by simp [e]),rfl⟩

def invert : CompactFunctions H σ →ₗ[κ] space H σ where
  toFun f := ⟨fun g => eval H σ f.val g⁻¹,by
    refine ⟨fun g a => ?_,?_⟩
    · change eval H σ f.val (g*a.val)⁻¹ = _
      rw [mul_inv_rev]
      exact f.1.1.2 a⁻¹ g⁻¹
    apply ((quotientSupport_finite H σ ho f).image
      (QuotientGroup.quotientRightRelEquivQuotientLeftRel H)).subset
    rintro _ ⟨g,hg,rfl⟩
    refine ⟨quotientMap H g⁻¹,⟨_,hg,rfl⟩,?_⟩
    change (QuotientGroup.mk ((g⁻¹)⁻¹) : G ⧸ H) = QuotientGroup.mk g
    rw [inv_inv]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem translate (g : G) (f : CompactFunctions H σ) (x : G) :
    (invert H ho σ (compactInduced H σ g f)).val x = (invert H ho σ f).val (g⁻¹*x) := by
  change eval H σ (compactInduced H σ g f).val x⁻¹ = eval H σ f.val (g⁻¹*x)⁻¹
  rw [eval_compactInduced,mul_inv_rev,inv_inv]

theorem invert_injective : Function.Injective (invert H ho σ) := by
  intro f t eq
  apply compactFunctions_ext
  intro g
  have e := congrArg (fun z : space H σ => z.val g⁻¹) eq
  change eval H σ f.val (g⁻¹)⁻¹ = eval H σ t.val (g⁻¹)⁻¹ at e
  rwa [inv_inv] at e

end CuspidalInduction.LeftModel
