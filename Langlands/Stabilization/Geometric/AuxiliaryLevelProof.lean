import Langlands.Stabilization.Geometric.AuxiliaryLevel
import Langlands.Stabilization.Geometric.LevelEvaluationProof
import Langlands.Stabilization.Geometric.GeometricExpansionProof

/-! # Identification and evaluation of the smaller stable difference in (10.12) -/

noncomputable section

open Langlands.Global Filter
open scoped Classical

universe u v w r

namespace Langlands.Stabilization.Geometric

variable {F : Type u} [Field F] [NumberField F]

private theorem residual_on_stable {G : GlobalKGroup F} {Z : GlobalCentralTorus G}
    {ζ : Z.Character} {V : Finset (Place F)} {T : GeometricTests ζ V}
    {D : DistributionBasis ζ V T} {C : CoefficientFamilies.{u,v,w,r} D}
    {k : GeometricRange} {E : Set D.Γ} {L : Set D.ΔE}
    (hs : C.FormSupport k) (hc : C.Covers k E L)
    (hq : G.toMultipleGroup.IsQuasiSplit) (g : T.space)
    (hb : ∀ δ ∈ L, C.residualTerm k g δ ≠ 0 → δ ∈ D.Δ) :
    C.residualForm k hq g = ∑ᶠ d : ↥D.Δ, C.residualTerm k g d.val := by
  have hx := (((geometricExpansion C).1 k hs).2.2.2.2.2 E L hc).2.2.1 hq g
  rw [hx, finsum_set_coe_eq_finsum_mem, finsum_mem_def, finsum_mem_def]
  apply finsum_congr
  intro δ
  by_cases hn : C.residualTerm k g δ = 0
  · simp [Set.indicator, hn]
  have hd := hc.2.2 hq δ (left_ne_zero_of_mul hn)
  rw [Set.indicator_of_mem hd, Set.indicator_of_mem (hb δ hd hn)]

variable {A : CoefficientCase.{u,v,w,r} F} {e : A.C.proper.reps.Index}
    {B : CoefficientFamilies.{u,v,w,r} (A.C.proper.aux e).basis}

private theorem original_lower (hu : A.Uses e B) {L : OrbitalLevis (A.auxiliary e B)}
    (hr : ∀ j, (L.levi j).RestrictionLaws) (hs : B.FormSupport .orbital)
    (hc : B.Covers .orbital L.ΓE L.ΔE)
    (hb : ∀ δ ∈ L.ΔE, δ ∉ L.Δ → B.b (A.C.proper.aux e).quasiSplit δ = 0)
    (g : (A.C.proper.aux e).tests.space) :
    A.C.lowerForm .orbital e g = B.residualForm .orbital (A.C.proper.aux e).quasiSplit g := by
  have hstable (δ) (hd : δ ∈ L.ΔE) (hn : B.residualTerm .orbital g δ ≠ 0) :
      δ ∈ (A.C.proper.aux e).basis.Δ := by
    have h : δ ∈ L.Δ := Classical.byContradiction fun h =>
      left_ne_zero_of_mul hn (hb δ hd h)
    rcases h with h | ⟨j, ν, hν, hn'⟩
    · exact h.2
    exact ((hr j).2.2 δ ν hn').mpr hν.2
  rw [residual_on_stable hs hc _ g hstable]
  apply finsum_congr
  intro d
  unfold CoefficientFamilies.lowerTerm
  rw [(hu d).2.1]
  rfl

private theorem carried_lower {Z : CoefficientCase.{u,v,w,r} F}
    {t : ↥Z.D.Δ ≃ ↥(A.C.proper.aux e).basis.Δ} (hc : A.Carries e Z t)
    (d : ↥Z.D.Δ) :
    A.C.lower .elliptic ⟨e, t d⟩ =
      if Z.D.admissibleΔE d.val then Z.C.residualCoordinates .elliptic d.val.1 d.val.2 else 0 := by
  obtain ⟨C, hu, rfl, rfl⟩ := hc
  exact (hu d).2.2

variable [DecidableEq (Place F)] {S : Finset (Place F)} {Y : A.Enlargement S}
    {u : Y.P.tests} {f : A.T.space}

private theorem enlarged_lower (H : Y.LevelTransfers u f)
    {Z : (A.auxiliary e B).Enlargement S} {v : Z.P.tests}
    (hf : (H.Q e).Fits Z v) (hs : Z.C.FormSupport .elliptic)
    (he : Z.C.EllipticInputs) (ha : Z.EllipticAt v (H.g e)) :
    Y.C.lowerForm .elliptic (H.σ e) (H.gS (H.σ e)) =
      Z.C.residualForm .elliptic (A.C.proper.aux e).quasiSplit (Z.P.tensor (H.g e) v) := by
  obtain ⟨C, hc, hz⟩ := hf
  obtain ⟨rfl, hv⟩ := Sigma.mk.inj hz
  cases eq_of_heq hv
  have cover := ((geometricExpansion C).2 he).1
  let g := (H.Q e).P.tensor (H.g e) (H.Q e).unit
  have hq := (A.C.proper.aux e).quasiSplit
  have hstable (δ) (hd : δ ∈ C.ΔEell) (hn : C.residualTerm .elliptic g δ ≠ 0) :
      δ ∈ (H.Q e).D.Δ := by
    have had := ha.2 δ hd (right_ne_zero_of_mul hn)
    exact Classical.byContradiction fun h =>
      left_ne_zero_of_mul hn (ha.1 hq δ hd had fun h' => h h'.2)
  refine Eq.trans ?_ (residual_on_stable (C := C) hs cover hq g hstable).symm
  unfold CoefficientFamilies.lowerForm
  rw [← finsum_comp_equiv (H.Q e).transport]
  apply finsum_congr
  intro d
  have hv : (Y.C.proper.aux (H.σ e)).basis.endoscopic ((H.Q e).transport d).val
      (H.gS (H.σ e)) = (H.Q e).D.endoscopic d.val g := by
    rw [(H.matchesS _).2 _ _ (H.matchS _) _, show (H.Q e).D.endoscopic d.val g = _
      from H.unit e d]
    cases (Y.C.proper.aux (H.σ e)).image ((H.Q e).transport d) <;> rfl
  have hl : Y.C.lower .elliptic ⟨H.σ e, (H.Q e).transport d⟩ =
      if (H.Q e).D.admissibleΔE d.val then C.residualCoordinates .elliptic d.val.1 d.val.2
      else 0 := carried_lower hc d
  unfold CoefficientFamilies.lowerTerm CoefficientFamilies.residualTerm
  rw [hl, hv]
  by_cases hd : (H.Q e).D.admissibleΔE d.val
  · rw [ite_eq_left hd]
  rw [ite_eq_right hd, zero_mul]
  exact Eq.symm (Classical.byContradiction fun hn =>
    hd (ha.2 d.val (cover.2.2 hq d.val (left_ne_zero_of_mul hn)) (right_ne_zero_of_mul hn)))

theorem auxiliaryLevel : AuxiliaryLevelStatement.{u,v,w,r} := by
  intro E F _ _ _ A e B hu L W X hM sM hr discrete cover hb formula g
  have hq := (A.C.proper.aux e).quasiSplit
  have heval := (levelEvaluation E.1 W X hr cover).2 discrete hq hM sM formula g
  refine heval.mono ?_
  intro S hs h htest hell Y u f H hg hfit t ht hsub
  have hpair := E.2 Y u H.enlarged H.matchesS f H.g H.gS H.σ H.Q H.matchS
    H.σ.injective H.weight H.unit H.products H.outside
  refine Eq.trans ?_ (hs h htest t ht hsub).2
  unfold CoefficientCase.Enlargement.LevelTransfers.gap CoefficientCase.Enlargement.stableGap
  rw [← hpair.2.2.1 e]
  subst g
  exact congrArg₂ (· - ·) (original_lower hu hr htest.original cover hb _)
    (enlarged_lower H hfit htest.enlarged htest.elliptic hell)

end Langlands.Stabilization.Geometric
