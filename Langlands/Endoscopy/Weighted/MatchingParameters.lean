import Langlands.Endoscopy.Weighted.ParameterRestriction
import Langlands.Endoscopy.Weighted.JointAction

/-! # Matching through the ordinary Levi projection and induced root systems -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open Nonstandard

variable {Γ : Type*} [Group Γ] [Finite Γ] {k : Type*} [Field k] [Finite k]
  {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {L : Type*} [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  {π₀ : Gal(AlgebraicClosure k/k) →* Γ} {π : UnramifiedQuotient F Γ}
  {π' : UnramifiedQuotient L Γ} {D H : BasedDatum} {ρ σ : Γ →* D.datum.Aut}
  {S M : Set D.I} {η : Γ →* H.datum.Aut} {T : Set H.I} {N : ℕ}

/-- Tame coordinates in which a given unramified quotient agrees with the
common residue quotient. -/
structure LabelField (π₀ : Gal(AlgebraicClosure k/k) →* Γ) (π : UnramifiedQuotient F Γ) where
  frame : FieldFrame k F
  tame : TameFrame frame
  grading : TameGrading tame
  matches_quotient : tame.MatchesQuotient π.proj π₀

variable {P : LabelField π₀ π} {Q : LabelField π₀ π'}

/-- Both parameters have the indicated common tame label, up to Levi Weyl action. -/
def RegularParameter.Matches (P : LabelField π₀ π) (Q : LabelField π₀ π')
    (b : RegularParameter π ρ S) (c : RegularParameter π' ρ S) : Prop :=
  ∃ z : StableLabelSpace π₀ ρ S, b.HasLabel P.grading z ∧ c.HasLabel Q.grading z

theorem LabelField.labelling (P : LabelField π₀ π) (hp : WaldspurgerGood N (ringChar k))
    (hr : Module.finrank ℤ D.X ≤ N) (h : RegularLabellingStatement P.grading π π₀ ρ S) :
    ∃ f : RegularParameter π ρ S → StableLabelSpace π₀ ρ S, IsRegularLabelling P.grading f :=
  (h P.matches_quotient (jointAction D ρ) le_sup_left (hp.jointAction_unit hr ρ)
    (fun γ => (show ρ.range ≤ jointAction D ρ from le_sup_right)
      ⟨γ, rfl⟩)).exists

omit [Finite k] in
theorem WaldspurgerGood.weyl_unit (hg : WaldspurgerGood N (ringChar k))
    (hr : Module.finrank ℤ D.X ≤ N) (ρ : Γ →* D.datum.Aut) :
    IsUnit (Nat.card D.datum.weylGroup : AlgebraicClosure k) := by
  apply isUnit_of_dvd_unit _ (hg.jointAction_unit hr ρ)
  exact Nat.cast_dvd_cast (Subgroup.card_dvd_of_le (show D.datum.weylGroup ≤
    jointAction D ρ from le_sup_left))

theorem LabelField.exists_match (hp : WaldspurgerGood N (ringChar k))
    (hr : Module.finrank ℤ D.X ≤ N) (h : RegularLabellingStatement P.grading π π₀ ρ S)
    (h' : RegularLabellingStatement Q.grading π' π₀ ρ S) (b : RegularParameter π ρ S) :
    ∃ c : RegularParameter π' ρ S, RegularParameter.Matches P Q b c ∧
      (c.Integral ↔ b.Integral) := by
  obtain ⟨f, hf⟩ := P.labelling hp hr h
  obtain ⟨g, hg⟩ := Q.labelling hp hr h'
  obtain ⟨c, hc, hi⟩ := hf.matching hg b
  exact ⟨c, ⟨f b, (hf.2.1 _ _).mpr rfl, (hg.2.1 _ _).mpr hc⟩, hi⟩

theorem IsParameterProjection.integral_iff
    {p : RegularParameter π ρ S → RegularParameter π σ M}
    (hp : IsParameterProjection p) (b : RegularParameter π ρ S) :
    (p b).Integral ↔ b.Integral := by
  obtain ⟨X, hx, _⟩ := b.property.1
  rw [(p b).integral_iff (hp b X hx), b.integral_iff hx]

namespace RegularParameter.Matches

variable {b : RegularParameter π ρ S} {c : RegularParameter π' ρ S}

theorem symm (h : Matches P Q b c) : Matches Q P c b := by
  obtain ⟨z, hb, hc⟩ := h
  exact ⟨z, hc, hb⟩

/-- Projecting to the ordinary Levi quotient retains a shared representative
of the two labels, even though the map of parameter spaces can have fibres. -/
theorem project (h : Matches P Q b c)
    {p : RegularParameter π ρ S → RegularParameter π σ M}
    {q : RegularParameter π' ρ S → RegularParameter π' σ M}
    (hp : IsParameterProjection p) (hq : IsParameterProjection q)
    (hg : WaldspurgerGood N (ringChar k)) (hr : Module.finrank ℤ D.X ≤ N)
    (hf : RegularLabellingStatement P.grading π π₀ σ M)
    (hf' : RegularLabellingStatement Q.grading π' π₀ σ M) :
    Matches P Q (p b) (q c) := by
  obtain ⟨z, hb, hc⟩ := h
  obtain ⟨l, hl⟩ := labelOrbit_surjective S z.val
  obtain ⟨X, hx, hX⟩ := hb.representative hl
  obtain ⟨Y, hy, hY⟩ := hc.representative hl
  obtain ⟨f, h₁⟩ := P.labelling hg hr hf
  obtain ⟨g, h₂⟩ := Q.labelling hg hr hf'
  have hu := hg.weyl_unit hr σ
  have hfb := (h₁.2.1 (p b) (f (p b))).mpr rfl
  have hgc := (h₂.2.1 (q c) (g (q c))).mpr rfl
  obtain ⟨m, hm, em⟩ := hfb.at_point (hp _ _ hx)
  obtain ⟨n, hn, en⟩ := hgc.at_point (hq _ _ hy)
  have hmn : m = n := HasToralLabel.restrict_eq (LinearEquiv.refl ℤ D.X)
    (fun i => ⟨i, rfl⟩) hu hX hY hm hn
  refine ⟨f (p b), hfb, (h₂.2.1 _ _).mpr ?_⟩
  apply Subtype.ext
  rw [← em, ← en, hmn]

/-- For an induced system the character lattice has the same rank, so the
original prime bound also controls the Weyl group of the target. -/
theorem restrict (h : Matches P Q b c) (R : ParameterRestriction ρ η S T)
    (hg : WaldspurgerGood N (ringChar k)) (hr : Module.finrank ℤ D.X ≤ N)
    (hf : RegularLabellingStatement P.grading π π₀ η T)
    (hf' : RegularLabellingStatement Q.grading π' π₀ η T) :
    Matches P Q (R.map b) (R.map c) := by
  have hr' : Module.finrank ℤ H.X ≤ N := R.e.finrank_eq.trans_le hr
  have hu := hg.weyl_unit hr' η
  obtain ⟨z, hb, hc⟩ := h
  obtain ⟨f, h₁⟩ := P.labelling hg hr' hf
  obtain ⟨g, h₂⟩ := Q.labelling hg hr' hf'
  have hfb := (h₁.2.1 (R.map b) (f (R.map b))).mpr rfl
  have hgc := (h₂.2.1 (R.map c) (g (R.map c))).mpr rfl
  exact ⟨f (R.map b), hfb, (h₂.2.1 _ _).mpr (R.label_eq hu hb hc hfb hgc).symm⟩

end RegularParameter.Matches

end Langlands.Endoscopy.Weighted
