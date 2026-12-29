import Langlands.Endoscopy.Classification.ProperReflection
import Langlands.Endoscopy.Classification.CharacterLevels

/-! # Finite samples of overlap pairs for the simultaneous flip -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PacketTable.Transfers.Operators
open Packet Packet.BlockProjection HarmonicAnalysis
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2000000
universe u v w i g r o a b c d
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,max g r,o} K} {x : Key K}
    {D : B.Transfers.{u,v,w,i,g,max g r,o,a}} {R : D.Operators} {p : B.Presentation x}
    {s : A (B.P x).I}

/-- Keep the GL product and each simultaneous flip trace before weighting. -/
def flipVector (R : D.Operators) (p : B.Presentation x) (s : A (B.P x).I)
    (z : D.OverlapPair x s) : ℂ × (p.Class → ℂ) :=
  (z.product, fun c => BaseChange.twistedDistribution (B.group x).haar (R.ind p c) (R.adm p c)
    (R.selfMap p p.flipAll c).toLinearMap z.source)

/-- The weights include every occurrence of each label. -/
def flipRow (p : B.Presentation x) (s : A (B.P x).I) : (p.Class → ℂ) →ₗ[ℂ] ℂ :=
  (↑(B.C.kind (B.P x).group).index : ℂ)⁻¹ •
    B.weightRow p.residual (project p.keep s + (B.P p.residual).sArthur)

theorem flipRow_apply (z : D.OverlapPair x s) :
    flipRow.{u,v,w,i,g,r,o} p s (flipVector.{u,v,w,i,g,r,o,a} R p s z).2 =
      flipForm.{u,v,w,i,g,r,o,a} R p (project p.keep s) z.source := by
  simp only [flipRow,flipForm,LinearMap.smul_apply,LinearMap.sum_apply,smul_eq_mul]
  rfl

structure FlipBasis (R : D.Operators) (p : B.Presentation x) (s : A (B.P x).I) where
  n : ℕ
  sample : Fin n → D.OverlapPair x s
  independent : LinearIndependent ℂ (flipVector.{u,v,w,i,g,r,o,a} R p s ∘ sample)
  spans : Submodule.span ℂ (Set.range (flipVector.{u,v,w,i,g,r,o,a} R p s ∘ sample)) =
    Submodule.span ℂ (Set.range (flipVector.{u,v,w,i,g,r,o,a} R p s))

namespace FlipBasis
open private LocalGroup.CosetBasis.select from Langlands.Endoscopy.Classification.ComponentCosets

theorem exists_basis (R : D.Operators) (p : B.Presentation x) (s : A (B.P x).I) :
    Nonempty (FlipBasis.{u,v,w,i,g,r,o,a} R p s) := by
  obtain ⟨n,t,h,e⟩ := LocalGroup.CosetBasis.select (flipVector.{u,v,w,i,g,r,o,a} R p s)
  exact ⟨⟨n,t,h,e⟩⟩

variable (C : FlipBasis.{u,v,w,i,g,r,o,a} R p s)

theorem bound : C.n ≤ 1 + Fintype.card p.Class := by
  simpa only [Fintype.card_fin,Module.finrank_prod,Module.finrank_self,
    Module.finrank_fintype_fun_eq_card] using C.independent.fintype_card_le_finrank

def column (j : Fin C.n) := flipVector.{u,v,w,i,g,r,o,a} R p s (C.sample j)

def Tests : Prop := ∀ j, (C.column j).1 = flipRow.{u,v,w,i,g,r,o} p s (C.column j).2

/-- All GL products are tested by the same finite list for every linear row. -/
theorem detects (L : (p.Class → ℂ) →ₗ[ℂ] ℂ) :
    (∀ z : D.OverlapPair x s, z.product = L (flipVector.{u,v,w,i,g,r,o,a} R p s z).2) ↔
    ∀ j, (C.column j).1 = L (C.column j).2 := by
  refine ⟨fun h j => h (C.sample j),fun h z => ?_⟩
  let F : ℂ × (p.Class → ℂ) →ₗ[ℂ] ℂ := LinearMap.fst ℂ _ _ - L.comp (LinearMap.snd ℂ _ _)
  have he : Submodule.span ℂ (Set.range (flipVector.{u,v,w,i,g,r,o,a} R p s)) ≤
      LinearMap.ker F := by
    rw [← C.spans]
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact LinearMap.mem_ker.mpr (sub_eq_zero.mpr (h j))
  exact sub_eq_zero.mp (LinearMap.mem_ker.mp (he (Submodule.subset_span (Set.mem_range_self z))))

theorem tests_iff : C.Tests ↔ FlipTests.{u,v,w,i,g,r,o,a} R p s := by
  unfold Tests FlipTests
  rw [← C.detects]
  exact forall_congr' fun z => by rw [flipRow_apply.{u,v,w,i,g,r,o,a} (R := R) (p := p) z]

/-- A valid comparison forces the sampled residual trace vectors themselves
 to be independent, losing the extra dimension for the GL product. -/
theorem bound_of_tests (h : C.Tests) : C.n ≤ Fintype.card p.Class := by
  let v : Fin C.n → p.Class → ℂ := fun j => (C.column j).2
  let L := (flipRow.{u,v,w,i,g,r,o} p s).prod (LinearMap.id : (p.Class → ℂ) →ₗ[ℂ] (p.Class → ℂ))
  have e : L ∘ v = flipVector.{u,v,w,i,g,r,o,a} R p s ∘ C.sample := by
    funext j
    exact Prod.ext (h j).symm rfl
  have hi : LinearIndependent ℂ v := LinearIndependent.of_comp L (e.symm ▸ C.independent)
  simpa only [Fintype.card_fin,Module.finrank_fintype_fun_eq_card] using hi.fintype_card_le_finrank

end FlipBasis
end Langlands.Endoscopy.Classification.PacketTable.Transfers.Operators
