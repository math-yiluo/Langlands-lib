import Langlands.Stabilization.Global.StandardRows

/-! # The local character formula on the individual Hecke spaces -/

noncomputable section
set_option autoImplicit false
open scoped Classical ComplexOrder
open Langlands.Analysis.OperatorIdeals Langlands.TraceFormula.Ordinary.WeightedCharacter

namespace Langlands.Stabilization.Global
universe i r k z y t

namespace LocalFamily.Expansion.Standards.Descent
variable {A : LocalFamily.{i,r}} {P : LocalFamily.Expansion.{i,r,k,z} A}
  {S : Standards.{i,r,k,z,y,t} P} (D : S.Descent)

private theorem formula (hf : StandardFourierStatement.{y,t})
    (ht : RGroup.TraceStatement.{0,0,y,t}) (h : D.Leading) : (D.presentation h).Formula := by
  intro l g
  rw [S.formula]
  change _ = ∑ b ∈ D.terms l, (S.n l b.1 : ℂ) * D.pairing b * (D.γ b : ℂ) *
    (D.lift b).value (D.descend b (g (S.coord b.1)))
  rw [terms, Finset.sum_sigma]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [(hf ht (S.block a)).2.2.1, Finset.mul_sum, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [D.constantTerm a r, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [pairing, mul_assoc]

private theorem classes (h : D.Leading) : (D.model h).FiniteClasses := by
  refine ⟨S.Class,D.key,D.finite,?_⟩
  intro l b hb _
  have hm : b ∈ D.terms l := hb
  have hs := Finsupp.mem_support_iff.mp (Finset.mem_sigma.mp hm).1
  change D.key (D.orbit b) = D.key (D.orbit (D.first l))
  exact (D.same b).trans ((S.same l _ hs).trans (D.same (D.first l)).symm)

end LocalFamily.Expansion.Standards.Descent

theorem standardRows : StandardRowsStatement := by
  intro hf ht A P S D
  have h : D.Leading :=
    ⟨fun b hb => (hf ht (S.block b.1)).2.2.2.1 _ _ hb,
      fun a => (hf ht (S.block a)).2.2.2.2⟩
  exact ⟨h,D.formula hf ht h,D.classes h⟩

end Langlands.Stabilization.Global
