import Langlands.Endoscopy.Weighted.RegularChartComparison
import Langlands.Endoscopy.Weighted.LabelLatticeActionProof
import Langlands.Endoscopy.Weighted.TameCentralizersProof

/-! # Conjugacy on all tame coordinates and comparison of positive volumes -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal ENNReal
open Langlands.GroupScheme Langlands.Endoscopy.Nonstandard Langlands.Ngo.Nonstandard

namespace Langlands.Endoscopy.Weighted

open LocalGalois.Separable

universe u v w s t r

section

variable {k : Type t} [Field k] [Finite k] {F : Type s} [Field F]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {A : FieldFrame k F} {B : TameFrame A}

private theorem absolute_coordinates (h : TameOperatorStatement.{s,t}) (B : TameFrame A) :
    (∀ g : Gal(SeparableClosure F/F), ∃ τ : TameOperator k, τ.RealizedBy B g) ∧
    (∀ τ : TameOperator k, ∃ g : Gal(SeparableClosure F/F), τ.RealizedBy B g) := by
  obtain ⟨hn, hreal, hcoord⟩ := h B
  let r : Gal(SeparableClosure F/F) →* Gal(B.tameField/F) :=
    AlgEquiv.restrictNormalHom B.tameField
  have hr (g : Gal(SeparableClosure F/F)) (x : B.tameField) :
      g x.val = (r g x).val := (AlgEquiv.restrictNormalHom_apply B.tameField g x).symm
  constructor
  · intro g
    obtain ⟨τ, ht, _⟩ := hcoord (r g)
    exact ⟨τ, r g, ht, hr g⟩
  · intro τ
    obtain ⟨σ, hs, _⟩ := hreal τ
    have hsurj : Function.Surjective r := AlgEquiv.restrictNormalHom_surjective (SeparableClosure F)
    obtain ⟨g, rfl⟩ := hsurj σ
    exact ⟨g, r g, hs, hr g⟩

theorem RegularParameter.HasLabel.representative_at_point {D : BasedDatum} {S : Set D.I}
    {Γ : Type*} [Group Γ] [Finite Γ] {ρ : Γ →* D.datum.Aut}
    {π₀ : Gal(AlgebraicClosure k/k) →* Γ} {P : TameGrading B} {π : UnramifiedQuotient F Γ}
    {b : RegularParameter π ρ S} {z : StableLabelSpace π₀ ρ S}
    (hb : b.HasLabel P z) {X : ToralPoint D (SeparableClosure F)} (hx : toralOrbit S X = b.val) :
    ∃ Y : ToralPoint D B.tameField, ∃ l, B.geometricPoint Y = X ∧
      labelOrbit S l = z.val ∧ HasToralLabel P.graded Y l := by
  obtain ⟨a, ha, Y, l, hy, hl, hY⟩ := hb
  have h : toralOrbit S (B.geometricPoint Y) = toralOrbit S X :=
    (congrArg B.geometricOrbit hy).trans (ha.trans hx.symm)
  obtain ⟨w, hw, he⟩ := toralOrbit_eq_iff.mp h
  exact ⟨weylPoint w Y, weylLabel w l, he,
    (toralLabelEq hw l).symm.trans hl, hY.weyl hw⟩
where
  toralLabelEq {w : D.X ≃ₗ[ℤ] D.X} (hw : w ∈ leviWeyl D S)
      (l : ToralLabel D (AlgebraicClosure k)) :
      labelOrbit S l = labelOrbit S (weylLabel w l) :=
    labelOrbit_eq_iff.mpr ⟨w, hw, rfl⟩

end

theorem regularChartComparison {D : BasedDatum.{u,v,w}} (S : Set D.I)
    {Γ : Type*} [Group Γ] [Finite Γ] (ρ : Γ →* D.datum.Aut)
    {k : Type t} [Field k] [Finite k] (π₀ : Gal(AlgebraicClosure k/k) →* Γ)
    {F : Type s} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {A : FieldFrame k F} {B : TameFrame A} (P : TameGrading B) (π : UnramifiedQuotient F Γ)
    {L : Type r} [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    {A' : FieldFrame k L} {B' : TameFrame A'} (Q : TameGrading B') (π' : UnramifiedQuotient L Γ)
    (b : RegularParameter π ρ S) (c : RegularParameter π' ρ S) (z : StableLabelSpace π₀ ρ S)
    (X : ToralPoint D (SeparableClosure F)) (Y : ToralPoint D (SeparableClosure L))
    {T : CommGroupScheme (Spec (CommRingCat.of F))} {U : CommGroupScheme (Spec (CommRingCat.of L))}
    [IsAffine T.X.left] [IsAffine U.X.left]
    (e : D.X ≃ₗ[ℤ] geometricCharacters T) (d : D.X ≃ₗ[ℤ] geometricCharacters U)
    (hT : IsTorus T.toGrp) (hU : IsTorus U.toGrp) :
    RegularChartComparisonStatement S ρ π₀ P π Q π' b c z X Y e d hT hU := by
  intro hop hop' hsec hsec' halg halg' hS hu hm hm' hb hc hX hY he hd R
  obtain ⟨a, l, rfl, hl, ha⟩ := hb.representative_at_point hX
  obtain ⟨a', m, rfl, hmz, ha'⟩ := hc.representative_at_point hY
  obtain ⟨w, hw, rfl⟩ := labelOrbit_eq_iff.mp (hl.trans hmz.symm)
  let a₀ := weylPoint w⁻¹ a'
  have h₀ : HasToralLabel Q.graded a₀ l := by
    have h := ha'.weyl (inv_mem hw)
    rwa [← weylLabel_mul, inv_mul_cancel, weylLabel_one] at h
  have hd₀ : ToralChart S ρ π'.proj (B'.geometricPoint a₀) (w.trans d) := by
    apply ToralChart.align hS hw
    change ToralChart S ρ π'.proj (B'.geometricPoint (weylPoint w (weylPoint w⁻¹ a'))) d
    rwa [← weylPoint_mul, mul_inv_cancel, weylPoint_one]
  have h := labelLatticeAction S ρ P π.proj π₀ a l e hop hsec halg hu hm ha he
  have h' := labelLatticeAction S ρ Q π'.proj π₀ a₀ l (w.trans d) hop' hsec' halg' hu hm' h₀ hd₀
  have hema : reductionMass e = labelOrbitMass z.val :=
    h.2.2.2.2.2 z.val ⟨a, l, rfl, hl, ha⟩
  have hdma : reductionMass d = labelOrbitMass z.val :=
    (reductionMass_trans w d).symm.trans (h'.2.2.2.2.2 z.val ⟨a₀, l, rfl, hl, h₀⟩)
  obtain ⟨hF, hk⟩ := absolute_coordinates hop B
  obtain ⟨hL, hk'⟩ := absolute_coordinates hop' B'
  refine ⟨?_, ?_, ?_, ⟨⟨w, hw⟩, ?_⟩, hema, hdma, ?_⟩
  · intro g
    obtain ⟨τ, ht⟩ := hF g
    obtain ⟨g', ht'⟩ := hk' τ
    exact ⟨g', τ, ht, ht'⟩
  · intro g'
    obtain ⟨τ, ht'⟩ := hL g'
    obtain ⟨g, ht⟩ := hk τ
    exact ⟨g, τ, ht, ht'⟩
  · rintro g g' ⟨τ, ⟨σ, hs, hg⟩, σ', hs', hg'⟩
    exact (tameInertiaCriterion B τ g σ hs hg).2.trans
      (tameInertiaCriterion B' τ g' σ' hs' hg').2.symm
  · rintro g g' ⟨τ, ⟨σ, hs, hg⟩, σ', hs', hg'⟩
    obtain ⟨v, hv, _⟩ := h.1 τ
    exact ((h.2.1 τ g σ hs hg v).mp hv).trans ((h'.2.1 τ g' σ' hs' hg' v).mp hv).symm
  · intro mu nu hmu hnu
    rw [hmu.2, hnu.2, hema, hdma]

end Langlands.Endoscopy.Weighted
