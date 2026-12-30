import Langlands.Stabilization.Geometric.OrdinaryPassage
import Langlands.Stabilization.Geometric.OrdinaryLevelsProof
import Langlands.Stabilization.Geometric.EndoscopicLevelFormsProof
import Langlands.Stabilization.Geometric.GeometricCorollarySupportProof

/-! # The passage from the elliptic comparison to the orbital comparison -/

noncomputable section

open Langlands.Global Filter
open scoped Classical

namespace Langlands.Stabilization.Geometric

open GeometricRange

namespace OrdinaryFamily.Solution.Levels.UnramifiedData

variable {F : Type} [Field F] [NumberField F] [DecidableEq (Place F)]
    {A : OrdinaryFamily F} {U : A.Solution} {D : U.Levels} {i : ↥A.settings}
    {Vram Vfund extra : Finset (Place F)} (R : D.UnramifiedData i Vram Vfund extra)

private theorem level_reduced (f : i.val.T.space) :
    ∀ᶠ S in atTop, ∀ h : i.val.V ⊆ S,
      (∀ v ∈ S \ i.val.V, v ∉ Vram \ extra ∧ v ∉ Vfund \ extra) →
      Nonempty ((D.X i S h).CoefficientInputs.{0,0,0,0,0} (D.W i) f (R.sM S h)) := by
  refine (R.level f).mono fun S hs h hv => hs h ?_
  intro v hmem
  by_cases he : v ∈ extra
  · exact Or.inr he
  · obtain ⟨hr, hf⟩ := hv v hmem
    exact Or.inl ⟨fun h₁ => hr (Finset.mem_sdiff.mpr ⟨h₁, he⟩),
      fun h₂ => hf (Finset.mem_sdiff.mpr ⟨h₂, he⟩)⟩

private theorem formulas
    (he : (D.L i).EndoscopicFormula (D.W i) (D.X i) R.sM R.quasi) : R.Formulas := by
  refine ⟨he, ?_⟩
  intro p
  have hf := discreteIndices_part (U.problem i) i.val.D.A (D.L i).ΓE (D.discrete i) p
  have hg := discreteIndices_part (U.problem i) i.val.D.B (D.L i).ΔE R.discrete p
  have he' : ∀ᶠ S in atTop, ∀ j ∈ {j | (⟨p, j⟩ : i.val.D.Γ) ∈ (D.L i).ΓE},
      ∀ h : i.val.V ⊆ S, (D.X i S h).EndoscopicFormulaAt (D.W i) ⟨p, j⟩ :=
    (eventually_all_finite hf).mpr fun j hj => he.1 _ hj
  by_cases hG : i.val.G.toMultipleGroup.IsQuasiSplit
  · have hs : ∀ᶠ S in atTop, ∀ d ∈ {d | (⟨p, d⟩ : i.val.D.ΔE) ∈ (D.L i).ΔE},
        ∀ h : i.val.V ⊆ S,
          (D.X i S h).StableFormulaAt (D.W i) hG (R.quasi hG) (R.sM S h) ⟨p, d⟩ :=
      (eventually_all_finite hg).mpr fun d hd => he.2 hG _ hd
    refine (he'.and hs).mono fun S hh h => ⟨fun j hj => hh.1 j hj h, ?_⟩
    intro hq d hd
    have hrow := hh.2 d hd h
    refine ⟨hrow, ?_⟩
    intro hn
    have hz : (D.X i S h).properStableRow (D.W i) (R.quasi hG) (R.sM S h) ⟨p, d⟩ = 0 := by
      apply finsum_eq_zero_of_forall_eq_zero
      intro j
      apply mul_eq_zero_of_right
      unfold OrbitalLevis.stableTerm
      exact ite_eq_right hn
    exact sub_eq_zero.mpr (hrow.trans (by rw [hz, add_zero]))
  · exact he'.mono fun _ hh h => ⟨fun j hj => hh j hj h, fun h => (hG h).elim⟩

end OrdinaryFamily.Solution.Levels.UnramifiedData

theorem ordinaryPassage : OrdinaryPassageStatement := by
  intro F _ _ _ A H U D i Vram Vfund extra hV R
  obtain ⟨hc, hh⟩ := (ordinaryLevels A H).2.2 U
  have hd := hh D
  have hv := (hd.2 i).2.1
  have hcrit := (hd.2 i).2.2.2.2.2.2.2
  have hred : (Vram \ extra) ∪ (Vfund \ extra) ⊆ i.val.V := by
    intro v hv
    rw [← Finset.union_sdiff_distrib] at hv
    obtain ⟨hm, hn⟩ := Finset.mem_sdiff.mp hv
    exact (Finset.mem_union.mp (hV hm)).resolve_right hn
  have he := leviCoefficientFormula endoscopicLevelForms (D.W i) (D.X i) R.sM R.quasi
    (Vram \ extra) (Vfund \ extra) hred hv (D.discrete i) R.discrete hcrit.1.1 R.level_reduced
  refine ⟨R.formulas he, ?_⟩
  intro hp hg
  let O := D.ordinaryData hd.1
  let I : (O i).SupportInputs.{0,0,0,0,0} (Vram \ extra) (Vfund \ extra) :=
    { sM := R.sM
      quasi := R.quasi
      variation := hv
      discrete := R.discrete
      level := R.level_reduced
      global := (hg.and hp).mono fun _ hh h => ⟨(hh.1 h).1, (hh.1 h).2, (hh.2 h).2.2⟩
      support := hp.mono fun _ hs h => ⟨(hs h).1, (hs h).2.1⟩ }
  obtain ⟨_, ho, hf, hs, hb⟩ := geometricCorollarySupport endoscopicLevelForms
    (A.system U.a) U.b D.L O hc.1 U.solves D.induction i _ _ hred I
  exact ⟨ho, hf, fun f => (hf f.val f.property).trans (hcrit.2.1 f), hs, hb⟩

end Langlands.Stabilization.Geometric
