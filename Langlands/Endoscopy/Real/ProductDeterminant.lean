import Langlands.Endoscopy.Real.ProductBlocks
import Langlands.Endoscopy.Parameter.LClassOperations

/-! # Recovering the marking character from the formal sum -/

noncomputable section
set_option autoImplicit false
open scoped Classical NumberField Matrix

namespace Langlands.Endoscopy.Real.ProductGlobalization

open Global Parameter Parameter.GlobalGL _root_.Matrix

universe u
variable {s : Shape}

section Local

variable {k : LocalKind} {W : Type u} [Group W] [TopologicalSpace W] {m n : ℕ}

/-- The determinant on the Weil group, counting each Arthur block with its dimension. -/
def sumDet (S : FormalSum (LocalLabel k W)) : W →* ℂˣ :=
  (S.map fun b => determinantLClass b.label ^ (b.n : ℕ)).prod

theorem sumDet_assemble (a : Rows s (LocalLabel k W)) (w : W) :
    sumDet (assemble a) w = ∏ i, determinantLClass (a i) w := by
  let ev : (W →* ℂˣ) →* ℂˣ :=
    { toFun χ := χ w, map_one' := rfl, map_mul' _ _ := rfl }
  rw [sumDet, assemble, Multiset.map_map]
  change (∏ i, determinantLClass (a i) ^ (1 : ℕ)) w = _
  refine Eq.trans (congrArg (fun f : W →* ℂˣ => f w) (Finset.prod_congr rfl
    (fun i _ => pow_one (determinantLClass (a i))))) ?_
  exact map_prod ev (fun i => determinantLClass (a i)) Finset.univ

theorem sumDet_representatives (ρ : ∀ i : s.I, LRep k W (s.rank i)) (t : LSource k W) :
    sumDet (assemble (s := s) (C := LocalLabel k W) (fun i => lClassOf (ρ i)))
      (weilProj k W t) = ∏ i, GeneralLinearGroup.det ((ρ i).val t) := by
  rw [sumDet_assemble]
  apply Finset.prod_congr rfl
  intro i _
  cases k with
  | archimedean => rfl
  | nonarchimedean =>
    obtain ⟨w,d⟩ := t
    exact determinantLClass_apply (ρ i) w d

theorem standardMap_det {Γ : Type u} [Group Γ] (ξ : Γ →* ℂˣ) (g : ComplexGL m)
    (h : ComplexGL n) (t : Γ) :
    GeneralLinearGroup.det (standardMap m n ξ ((g,h),t)).1 =
      GeneralLinearGroup.det g * (ξ t ^ n * GeneralLinearGroup.det h) := by
  have hs : GeneralLinearGroup.det (GeneralLinear.scalar (n := n) (ξ t) * h) =
      ξ t ^ n * GeneralLinearGroup.det h := by
    rw [map_mul, GeneralLinear.scalar, GeneralLinearGroup.det_scalar, Fintype.card_fin]
  rw [← hs]
  apply Units.ext
  change (standardMap m n ξ ((g,h),t)).1.val.det =
    g.val.det * (GeneralLinear.scalar (ξ t) * h).val.det
  rw [← det_submatrix_equiv_self finSumFinEquiv, standardMap_blocks, det_fromBlocks_zero₂₁]

variable {S : FormalSum (LocalLabel k W)} {η ξ : LSource k W →* ℂˣ}

theorem Presents.det {α : LRep k W m} {β : LRep k W n} (h : Presents s S α β ξ)
    (t : LSource k W) :
    sumDet S (weilProj k W t) = GeneralLinearGroup.det (α.val t) *
      (ξ t ^ n * GeneralLinearGroup.det (β.val t)) := by
  obtain ⟨ρ,r,rfl,h⟩ := h
  rw [sumDet_representatives, ← standardMap_det]
  apply Units.ext
  change _ = (standardMap m n ξ ((α.val t, β.val t), t)).1.val.det
  rw [h t, det_submatrix_equiv_self, Blocks.det]
  exact map_prod (Units.coeHom ℂ) (fun i => GeneralLinearGroup.det ((ρ i).val t)) Finset.univ

theorem StandardImage.det (h : StandardImage s η S) (hq : η ^ 2 = 1) :
    (sumDet S).comp (weilProj k W) = η := by
  obtain ⟨α, ha, (⟨_, β, hb, h⟩ | ⟨_, β, hb, h⟩)⟩ := h <;>
    apply MonoidHom.ext <;> intro t <;> rw [MonoidHom.comp_apply, h.det t,
      ← MonoidHom.comp_apply, ha.2, ← MonoidHom.comp_apply, hb.2]
  · simp
  · have ht : η t ^ 2 = 1 := congrArg (fun f : LSource k W →* ℂˣ => f t) hq
    simp [pow_succ, pow_mul, ht]

theorem StandardImage.unique {s' : Shape} (h : StandardImage s η S) (hq : η ^ 2 = 1)
    (h' : StandardImage s' ξ S) (hq' : ξ ^ 2 = 1) : η = ξ :=
  (h.det hq).symm.trans (h'.det hq')

end Local

variable {K : Type u} [Field K] [NumberField K] {v : FinitePlace K}
  {e : RecAt v} {δ δ' : Kˣ} {η ξ : Quasi v}
  {S : FormalSum (LocalLabel .nonarchimedean (WeilAt v))}

theorem FiniteStandardImage.det (h : FiniteStandardImage s e δ η S) (w : WeilAt v) :
    sumDet S w = η (artin v e w) := by
  have hq : CM.onSource e η ^ 2 = 1 := by
    apply MonoidHom.ext
    rintro ⟨w,d⟩
    have h₂ := h.1
    rw [sq] at h₂ ⊢
    exact congrArg (fun f : Quasi v => f (artin v e w)) h₂
  exact congrArg (fun f : LSource .nonarchimedean (WeilAt v) →* ℂˣ => f (w,1))
    (h.2.2.det hq)

theorem FiniteStandardImage.unique {s' : Shape} (h : FiniteStandardImage s e δ η S)
    (h' : FiniteStandardImage s' e δ' ξ S) : η = ξ := by
  ext x
  obtain ⟨w,rfl⟩ := artin_surjective v e x
  exact congrArg Units.val ((h.det w).symm.trans (h'.det w))

end Langlands.Endoscopy.Real.ProductGlobalization
