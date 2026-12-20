import Langlands.Endoscopy.Weighted.LabelledTorusIndex
import Langlands.Endoscopy.Weighted.TorusIndexProof
import Langlands.Endoscopy.Weighted.RegularChartComparisonProof
import Langlands.Endoscopy.Weighted.TameEquivarianceProof
import Langlands.Endoscopy.Weighted.ToralAlgorithmProof

/-! # Equivariance of residue characters at a tame label -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal ENNReal
open Langlands.GroupScheme Langlands.Endoscopy.Nonstandard Langlands.Ngo.Nonstandard

namespace Langlands.Endoscopy.Weighted

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

section

variable {D : BasedDatum} {S : Set D.I} {Γ : Type*} [Group Γ] {ρ : Γ →* D.datum.Aut}
    {k : Type*} [Field k] [Finite k] {F : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    {π : Gal(SeparableClosure F/F) →* Γ} {π₀ : Gal(AlgebraicClosure k/k) →* Γ}
    {X : ToralPoint D B.tameField} {l : ToralLabel D (AlgebraicClosure k)}
    {T : CommGroupScheme (Spec (CommRingCat.of F))} [IsAffine T.X.left]
    {e : D.X ≃ₗ[ℤ] geometricCharacters T}

private theorem index_at_label (hT : IsTorus T.toGrp)
    (hu : IsUnit (Nat.card D.datum.weylGroup : AlgebraicClosure k))
    (hm : B.MatchesQuotient π π₀) (hl : HasToralLabel P.graded X l)
    (he : ToralChart S ρ π (B.geometricPoint X) e) :
    (torusPositive T hT).relIndex (Plancherel.rationalCommonNormKernel T.toGrp) =
      labelIndex S ρ π₀ l := by
  have h := labelLatticeAction S ρ P π π₀ X l e tameOperatorStatement tameEquivariance
    toralAlgorithm hu hm hl he
  obtain ⟨hn, hreal, hcoord⟩ := tameOperatorStatement B
  let r : Gal(SeparableClosure F/F) →* Gal(B.tameField/F) :=
    AlgEquiv.restrictNormalHom B.tameField
  have hr (g : Gal(SeparableClosure F/F)) (x : B.tameField) :
      g x.val = (r g x).val := (AlgEquiv.restrictNormalHom_apply B.tameField g x).symm
  apply TorusIndex.index_eq_card B e hT (labelResidueCharacters S ρ π₀ l)
  intro f
  apply and_congr_right
  intro _
  apply and_congr_left
  intro _
  constructor
  · intro hf g x
    obtain ⟨τ, ht, _⟩ := hcoord (r g)
    obtain ⟨w, hw, _⟩ := h.1 τ
    rw [(h.2.1 τ g (r g) ht (hr g) w).mp hw,
      ((B.realizes_iff τ (r g) g fun y => (hr g y).symm).mp ht).1]
    exact hf τ w hw x
  · intro hf τ w a hw x
    obtain ⟨σ, hs, _⟩ := hreal τ
    have hsurj : Function.Surjective r := AlgEquiv.restrictNormalHom_surjective (SeparableClosure F)
    obtain ⟨g, rfl⟩ := hsurj σ
    have hfx := hf g x
    rw [(h.2.1 τ g (r g) hs (hr g) w).mp hw,
      ((B.realizes_iff τ (r g) g fun y => (hr g y).symm).mp hs).1] at hfx
    exact hfx

end

/-- The compact index and volume are obtained from the residue characters
of the label, and the index descends to invariant Levi orbits. -/
theorem labelledTorusIndex {D : BasedDatum} (S : Set D.I)
    {Γ : Type*} [Group Γ] (ρ : Γ →* D.datum.Aut)
    {k : Type*} [Field k] [Finite k] {F : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {A : FieldFrame k F} {B : TameFrame A} (P : TameGrading B)
    (π : Gal(SeparableClosure F/F) →* Γ) (π₀ : Gal(AlgebraicClosure k/k) →* Γ)
    (X : ToralPoint D B.tameField) (l : ToralLabel D (AlgebraicClosure k))
    {T : CommGroupScheme (Spec (CommRingCat.of F))} [IsAffine T.X.left]
    (e : D.X ≃ₗ[ℤ] geometricCharacters T) (hT : IsTorus T.toGrp) :
    LabelledTorusIndexStatement S ρ P π π₀ X l e hT := by
  intro hu hm hl he K
  have hi := index_at_label (P := P) hT hu hm hl he
  have h := labelLatticeAction S ρ P π π₀ X l e tameOperatorStatement tameEquivariance
    toralAlgorithm hu hm hl he
  obtain ⟨_, _, hc, hp, hv⟩ := reductionHaar e hT
  obtain ⟨hpos, hvol⟩ := (hv K hc).2 hp
  refine ⟨hi, hi ▸ hpos, ?_, ?_⟩
  · intro mu hmu
    rw [hvol mu hmu, hi, h.2.2.2.2.1]
  · intro hS
    let l₀ := (labelOrbit_surjective S (labelOrbit S l)).choose
    obtain ⟨w, hw, hw'⟩ := labelOrbit_eq_iff.mp (labelOrbit_surjective S (labelOrbit S l)).choose_spec
    let Y := weylPoint w⁻¹ X
    have hy : HasToralLabel P.graded Y l₀ := by
      have ha := hl.weyl (inv_mem hw)
      rw [← hw', ← weylLabel_mul, inv_mul_cancel, weylLabel_one] at ha
      exact ha
    have hd : ToralChart S ρ π (B.geometricPoint Y) (w.trans e) := by
      apply ToralChart.align hS hw
      change ToralChart S ρ π (B.geometricPoint (weylPoint w (weylPoint w⁻¹ X))) e
      rwa [← weylPoint_mul, mul_inv_cancel, weylPoint_one]
    exact index_at_label (P := P) hT hu hm hy hd

/-- Across fields, arbitrary charts on two regular parameters with a common
label orbit have the same full compact index and reduction Haar volume. -/
theorem regularChartCompact {D : BasedDatum} (S : Set D.I)
    {Γ : Type*} [Group Γ] [Finite Γ] (ρ : Γ →* D.datum.Aut)
    {k : Type*} [Field k] [Finite k] (π₀ : Gal(AlgebraicClosure k/k) →* Γ)
    {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {A : FieldFrame k F} {B : TameFrame A} (P : TameGrading B) (π : UnramifiedQuotient F Γ)
    {L : Type*} [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    {A' : FieldFrame k L} {B' : TameFrame A'} (Q : TameGrading B') (π' : UnramifiedQuotient L Γ)
    (b : RegularParameter π ρ S) (c : RegularParameter π' ρ S) (z : StableLabelSpace π₀ ρ S)
    (X : ToralPoint D (SeparableClosure F)) (Y : ToralPoint D (SeparableClosure L))
    {T : CommGroupScheme (Spec (CommRingCat.of F))} {U : CommGroupScheme (Spec (CommRingCat.of L))}
    [IsAffine T.X.left] [IsAffine U.X.left]
    (e : D.X ≃ₗ[ℤ] geometricCharacters T) (d : D.X ≃ₗ[ℤ] geometricCharacters U)
    (hT : IsTorus T.toGrp) (hU : IsTorus U.toGrp)
    (hS : IsLevi D ρ S) (hu : IsUnit (Nat.card D.datum.weylGroup : AlgebraicClosure k))
    (hm : B.MatchesQuotient π.proj π₀) (hm' : B'.MatchesQuotient π'.proj π₀)
    (hb : b.HasLabel P z) (hc : c.HasLabel Q z) (hX : toralOrbit S X = b.val)
    (hY : toralOrbit S Y = c.val) (he : ToralChart S ρ π.proj X e)
    (hd : ToralChart S ρ π'.proj Y d) :
    let K := Plancherel.rationalCommonNormKernel T.toGrp
    let K' := Plancherel.rationalCommonNormKernel U.toGrp
    (torusPositive T hT).relIndex K = (torusPositive U hU).relIndex K' ∧
    ∀ (mu : pointMeasure T) (nu : pointMeasure U), ReductionHaar e hT mu → ReductionHaar d hU nu →
      mu (K : Set (rationalPoints T.toGrp)) = nu (K' : Set (rationalPoints U.toGrp)) := by
  intro K K'
  obtain ⟨h₁, h₂, _, ⟨w, hw⟩, hm₁, hm₂, _⟩ :=
    regularChartComparison S ρ π₀ P π Q π' b c z X Y e d hT hU
      tameOperatorStatement tameOperatorStatement tameEquivariance tameEquivariance
      toralAlgorithm toralAlgorithm hS hu hm hm' hb hc hX hY he hd
  have hi := torusIndex B B' e (w.val.trans d) hT hU h₁ h₂ hw
  refine ⟨hi, ?_⟩
  intro mu nu hmu hnu
  obtain ⟨_, _, hc₁, hp₁, hv₁⟩ := reductionHaar e hT
  obtain ⟨_, _, hc₂, hp₂, hv₂⟩ := reductionHaar d hU
  rw [((hv₁ K hc₁).2 hp₁).2 mu hmu, ((hv₂ K' hc₂).2 hp₂).2 nu hnu, hi, hm₁, hm₂]

end Langlands.Endoscopy.Weighted
