import Langlands.Algebra.HarishChandra.SplitCartanEquivalence
import Langlands.Algebra.HarishChandra.SplitCartanOfReductiveStatement
import Langlands.Algebra.HarishChandra.SplitCartanProduct
import Langlands.Algebra.ReductiveCenterDerived
import Mathlib.Algebra.Lie.Weights.RootSystem
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # Split Cartans of complex reductive Lie algebras -/

set_option autoImplicit false

noncomputable section

open LieAlgebra LieModule
open scoped LieAlgebra.Pi

namespace Langlands.Algebra.HarishChandra

universe u

variable {L : Type u} [LieRing L] [LieAlgebra ℂ L]

private theorem splitCartan_of_isKilling [FiniteDimensional ℂ L] [IsKilling ℂ L]
    (H : LieSubalgebra ℂ L) [H.IsCartanSubalgebra] : IsSplitCartan H := by
  have rootSpace_eq (α : H → ℂ) : genWeightSpace L α = weightSpace L α :=
    le_antisymm
      (fun x hx => (mem_weightSpace α x).mpr fun h => IsKilling.lie_eq_smul_of_mem_rootSpace hx h)
      (weightSpace_le_genWeightSpace L α)
  let toWeight (α : H → ℂ) (hα : weightSpace L α ≠ ⊥) : Weight ℂ H L :=
    ⟨α, by rwa [rootSpace_eq]⟩
  refine ⟨inferInstance, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [rootSpace_eq] using iSup_genWeightSpace_eq_top ℂ H L
  · rw [← rootSpace_eq]
    change (rootSpace H 0 : Submodule ℂ L) = H.toSubmodule
    rw [rootSpace_zero_eq]
    rfl
  · intro α hα hn
    let a := toWeight α hn
    rw [← rootSpace_eq]
    exact IsKilling.finrank_rootSpace_eq_one a hα
  · intro α hα hn
    let a := toWeight α hn
    obtain ⟨h, e, f, ht, he, hf⟩ := IsKilling.exists_isSl2Triple_of_weight_isNonZero (α := a) hα
    have hh := ht.h_eq_coroot (α := a) hα he hf
    refine ⟨e, ?_, f, ?_, IsKilling.coroot a, ht.lie_e_f.trans hh,
      IsKilling.root_apply_coroot (α := a) hα⟩
    · rwa [← rootSpace_eq]
    · change f ∈ weightSpace L (-⇑a)
      rw [← rootSpace_eq, ← Weight.coe_neg]
      exact hf
  · intro α hα hn c hc hcn
    let a := toWeight α hn
    let b := toWeight (c • α) hcn
    have hb : b.IsNonZero := smul_ne_zero hc hα
    obtain ⟨x, hx⟩ := Function.ne_iff.mp hα
    have hx' : α x ≠ 0 := by simpa using hx
    rcases IsKilling.eq_neg_or_eq_of_eq_smul a b hb c rfl with he | he
    · right
      have h := congrArg (fun r : Weight ℂ H L => (r : H → ℂ)) he
      rw [Weight.coe_neg] at h
      have he' : c * α x = -(α x) := congrFun h x
      exact mul_right_cancel₀ hx' (he'.trans (neg_one_mul _).symm)
    · left
      have he' : c * α x = α x := congrArg (fun r : Weight ℂ H L => r x) he
      exact mul_right_cancel₀ hx' (he'.trans (one_mul _).symm)

private theorem splitCartan_top_of_abelian [IsLieAbelian L] :
    IsSplitCartan (⊤ : LieSubalgebra ℂ L) := by
  have hZero : (weightSpace L (0 : (⊤ : LieSubalgebra ℂ L) → ℂ) :
      Submodule ℂ L) = ⊤ := by
    apply top_unique
    intro x _
    exact (mem_weightSpace _ _).mpr fun h => by
      rw [LieSubalgebra.coe_bracket_of_module, trivial_lie_zero]
      simp
  have hOther (α : (⊤ : LieSubalgebra ℂ L) → ℂ) (hα : α ≠ 0) :
      weightSpace L α = ⊥ := by
    obtain ⟨h, hh⟩ := Function.ne_iff.mp hα
    have hn : α h ≠ 0 := by simpa using hh
    apply bot_unique
    intro x hx
    have he := (mem_weightSpace _ _).mp hx h
    rw [LieSubalgebra.coe_bracket_of_module, trivial_lie_zero] at he
    simpa using (smul_eq_zero.mp he.symm).resolve_left hn
  have hAbelian : IsLieAbelian (⊤ : LieSubalgebra ℂ L) :=
    ⟨fun x y => Subtype.ext (trivial_lie_zero L L x y)⟩
  refine ⟨hAbelian, ?_, hZero, ?_, ?_, ?_⟩
  · apply top_unique
    have h : weightSpace L (0 : (⊤ : LieSubalgebra ℂ L) → ℂ) = ⊤ :=
      (LieSubmodule.toSubmodule_inj _ _).mp hZero
    simpa only [h] using
      (le_iSup (fun α : (⊤ : LieSubalgebra ℂ L) → ℂ => weightSpace L α) 0)
  all_goals exact fun α hα hn => (hn (hOther α hα)).elim

private def boolPiEquivProd (F : Bool → Type u) [∀ b, LieRing (F b)] [∀ b, LieAlgebra ℂ (F b)] :
    ((b : Bool) → F b) ≃ₗ⁅ℂ⁆ F true × F false where
  toFun x := (x true, x false)
  invFun x b := Bool.rec (motive := F) x.2 x.1 b
  left_inv x := funext (fun b => by cases b <;> rfl)
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' := rfl

private theorem splitCartan_boolProduct (F : Bool → Type u)
    [∀ b, LieRing (F b)] [∀ b, LieAlgebra ℂ (F b)]
    (B : (b : Bool) → LieSubalgebra ℂ (F b)) (hB : ∀ b, IsSplitCartan (B b)) :
    ∃ C : LieSubalgebra ℂ (F true × F false), IsSplitCartan C ∧
      ∀ x : F true × F false, x ∈ C ↔ x.1 ∈ B true ∧ x.2 ∈ B false := by
  let p := boolPiEquivProd F
  refine ⟨(LieSubalgebra.pi B).map p.toLieHom, (IsSplitCartan.pi B hB).map p, ?_⟩
  intro x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨LieSubalgebra.mem_pi.mp hy true, LieSubalgebra.mem_pi.mp hy false⟩
  · rintro ⟨hx₁, hx₂⟩
    refine ⟨p.symm x, LieSubalgebra.mem_pi.mpr ?_, p.apply_symm_apply x⟩
    intro b
    cases b
    · exact hx₂
    · exact hx₁

/-- In a complex reductive Lie algebra, a Cartan splits as the center and
a Cartan of the derived ideal. The decomposition into root spaces comes
from the latter factor. -/
theorem splitCartanOfReductive : SplitCartanOfReductiveStatement.{u} := by
  intro L _ _ _ _ H hH
  let Z := center ℂ L
  let D := derivedSeries ℂ L 1
  have hrad := HasCentralRadical.radical_eq_center (R := ℂ) (L := L)
  have := isKilling_centerQuotient hrad
  have : IsKilling ℂ D := isKilling_derived_of_radical_eq_center hrad
  let e : (Z × D) ≃ₗ⁅ℂ⁆ L := centerProdDerivedEquiv
  have hdecomp (x : L) : ((e.symm x).1 : L) + ((e.symm x).2 : L) = x :=
    e.apply_symm_apply x
  have hz (z : Z) : (z : L) ∈ H := by
    rw [← hH.self_normalizing, H.mem_normalizer_iff']
    exact fun y _ => z.property y ▸ H.zero_mem
  let J := H.comap D.incl
  have hj (x : L) (hx : x ∈ H) : (e.symm x).2 ∈ J := by
    change ((e.symm x).2 : L) ∈ H
    rw [eq_sub_of_add_eq' (hdecomp x)]
    exact H.sub_mem hx (hz (e.symm x).1)
  have hJ : J.IsCartanSubalgebra := by
    let incl : J →ₗ⁅ℂ⁆ H :=
      { toFun := fun x => ⟨((x : D) : L), x.property⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        map_lie' := fun {_ _} => rfl }
    have hinj : Function.Injective incl := by
      intro x y h
      have heq : ((x : D) : L) = (y : D) := congrArg (fun z : H => (z : L)) h
      exact Subtype.ext (Subtype.ext heq)
    refine ⟨hinj.lieAlgebra_isNilpotent, le_antisymm ?_ J.le_normalizer⟩
    intro d hd
    change (d : L) ∈ H
    rw [← hH.self_normalizing, H.mem_normalizer_iff]
    intro x hx
    rw [← hdecomp x, lie_add, (e.symm x).1.property d, zero_add]
    exact (J.mem_normalizer_iff d).mp hd _ (hj x hx)
  let F : Bool → Type u := fun b => Bool.rec D Z b
  let ringFamily : (b : Bool) → LieRing (F b) :=
    Bool.rec (motive := fun b => LieRing (F b)) inferInstance inferInstance
  let algebraFamily : (b : Bool) → @LieAlgebra ℂ (F b) _ (ringFamily b) :=
    Bool.rec (motive := fun b => @LieAlgebra ℂ (F b) _ (ringFamily b)) inferInstance inferInstance
  let B : (b : Bool) → @LieSubalgebra ℂ (F b) _ (ringFamily b) (algebraFamily b) :=
    Bool.rec (motive := fun b => @LieSubalgebra ℂ (F b) _ (ringFamily b) (algebraFamily b)) J ⊤
  have hB (b : Bool) : @IsSplitCartan (F b) (ringFamily b) (algebraFamily b) (B b) := by
    cases b
    · exact splitCartan_of_isKilling J
    · exact splitCartan_top_of_abelian
  obtain ⟨C, hC, hMem⟩ := @splitCartan_boolProduct F ringFamily algebraFamily B hB
  have hm : C.map e.toLieHom = H := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      change (y.1 : L) + (y.2 : L) ∈ H
      exact H.add_mem (hz y.1) ((hMem y).mp hy).2
    · intro hx
      exact ⟨e.symm x, (hMem _).mpr ⟨LieSubalgebra.mem_top _, hj x hx⟩, e.apply_symm_apply x⟩
  rw [← hm]
  exact hC.map e

end Langlands.Algebra.HarishChandra
