import Langlands.Stabilization.Global.HeckeComparisonRows

/-! # Proof of the comparison from marked rows -/

noncomputable section
set_option autoImplicit false
open scoped Classical
open Langlands.Global Langlands.Endoscopy.Parameter Langlands.Endoscopy.Data

namespace Langlands.Stabilization.Global
universe u i k z d a₁ b₁ c₁ y t

namespace LocalFamily.Expansion

private def Presented {A : LocalFamily.{d,a₁}} {P : LocalFamily.Expansion.{d,a₁,b₁,c₁} A}
    (X : Marked.{d,a₁,b₁,c₁,y} P) : Prop :=
  ∃ (M : PositiveCharacters.LocalRows.{b₁,d,d} P.I) (T : X.1.Presentation M),
    T.Formula ∧ M.FiniteClasses ∧ ∀ j, M.trivial (T.orbit (X.1.orbit j)) ↔ X.2 j

private theorem presented (H : ComparisonRowLemmas.{u,i,k,z,d,a₁,b₁,c₁,y,t})
    {A : LocalFamily.{d,a₁}} {P : LocalFamily.Expansion.{d,a₁,b₁,c₁} A}
    {R : Rows.{d,a₁,y,b₁,c₁} P} {central : R.J → Prop}
    (h : R.FromStandards.{d,a₁,b₁,c₁,y,t} central) : Presented (P := P) ⟨R, central⟩ := by
  obtain ⟨C,hC⟩ := h
  obtain ⟨n,hn⟩ := H.transition C
  obtain ⟨D,hD⟩ := hC n hn
  obtain ⟨hl,hform,hclasses⟩ := H.rows H.fourier H.trace D
  rw [hD hl]
  exact ⟨D.model hl, D.presentation hl, hform, hclasses, fun _ => Iff.rfl⟩

end LocalFamily.Expansion

theorem heckeComparisonRows : HeckeComparisonRowsStatement.{u,i,k,z,d,a₁,b₁,c₁,y,t} := by
  intro H F _ _ X I W _ _ L a S datum ell σ ha E K central M hlevel hv hu
  obtain ⟨hp,hi⟩ := H.products H.joint H.assembly H.tests
  have factors : K.B.Factors := by
    refine hp K.B M.twist ?_ ((H.blocks (A := S.family datum ell σ) (τ := _)).2 K.B M.blocks)
    rw [hlevel]
    exact hi S datum ell σ ha _ _ hv hu
  have orbital : K.OrbitalData := by
    refine ⟨factors, ?_, M.stable, fun e => ⟨M.tensor.C e⟩⟩
    intro v e f
    obtain ⟨g,hg,hfg⟩ := M.localMatch v e f
    rw [hfg, M.stable, hg]
  have spectral : K.SpectralProducts :=
    ((H.ramified H.tensor H.globalBasis H.localBasis H.linear (D := _)).2 K M.tensor).2
  have localRows := fun v => LocalFamily.Expansion.presented H (M.standards v)
  unfold LocalFamily.Expansion.Presented at localRows
  choose model presentation formula classes marked using localRows
  exact ⟨⟨orbital, spectral, model, presentation, formula, classes,
    fun v => H.sections.2 _ (M.charts v)⟩, marked⟩

end Langlands.Stabilization.Global
