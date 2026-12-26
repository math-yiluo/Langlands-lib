import Langlands.Stabilization.Geometric.LeviWeightedTerms
import Langlands.Stabilization.Geometric.ProperExpansionProof

/-! # Pairing the recursive coefficient vector with a weighted row -/

noncomputable section

open Langlands.Global
open scoped Classical

universe u v w r

namespace Langlands.Stabilization.Geometric

open GeometricRange CoefficientFamilies CoefficientFibre

namespace OrbitalLevis

private theorem collect {P Y : Type*} {J : P → Type*} (s : Finset P) (t : ∀ p, Finset (J p))
    (φ : (Σ p, J p) → Y) (hφ : Function.Injective φ) (f : Y → ℂ)
    (h : ∀ y, f y ≠ 0 → ∃ p ∈ s, ∃ i ∈ t p, φ ⟨p, i⟩ = y) :
    (Function.support f).Finite ∧ (∑ᶠ y, f y) = ∑ p ∈ s, ∑ i ∈ t p, f (φ ⟨p, i⟩) := by
  have hs : Function.support f ⊆ ((s.sigma t).image φ : Set Y) := by
    intro y hy
    obtain ⟨p, hp, i, hi, rfl⟩ := h y hy
    exact Finset.mem_image.mpr ⟨⟨p, i⟩, Finset.mem_sigma.mpr ⟨hp, hi⟩, rfl⟩
  refine ⟨(Finset.finite_toSet _).subset hs, ?_⟩
  rw [finsum_eq_sum_of_support_subset _ hs, Finset.sum_image hφ.injOn, Finset.sum_sigma]

private theorem restrict {I : Type*} (s : Set I) (a w : I → ℂ)
    (ha : ∀ i, a i ≠ 0 → i ∈ s) : (∑ᶠ i ∈ s, a i * w i) = ∑ᶠ i, a i * w i := by
  rw [finsum_mem_def]
  apply finsum_congr
  intro i
  by_cases hi : i ∈ s
  · rw [Set.indicator_of_mem hi]
  · rw [Set.indicator_of_notMem hi, not_ne_iff.mp (mt (ha i) hi), zero_mul]

variable {F : Type u} [Field F] [NumberField F] {A : CoefficientCase.{u,v,w,r} F}
    (L : OrbitalLevis A) (W : A.D.Γ → ℂ)

private def sees (p : A.ζ.Part A.V) : Prop :=
  ∃ i : A.D.gamma p, (⟨p, i⟩ : A.D.Γ) ∈ L.ΓE ∧ W ⟨p, i⟩ ≠ 0

private def pairing (p : A.ζ.Part A.V) : A.D.U p →ₗ[ℂ] ℂ :=
  (Finsupp.linearCombination ℂ (fun i => L.ΓE.indicator W ⟨p, i⟩)).comp
    (A.D.A p).repr.toLinearMap

private theorem row (p : A.ζ.Part A.V) (j : A.D.delta p) :
    L.transferred W ⟨p, j⟩ = L.pairing W p (A.D.B p j) := by
  rw [transferred, DistributionBasis.transfer, Finsupp.linearCombination_embDomain]
  rfl

private theorem visible {p : A.ζ.Part A.V} {j : A.D.delta p}
    (h : L.transferred W ⟨p, j⟩ ≠ 0) : L.sees W p := by
  by_contra hv
  apply h
  rw [L.row, pairing, LinearMap.comp_apply, Finsupp.linearCombination_apply, Finsupp.sum]
  apply Finset.sum_eq_zero
  intro i _
  by_cases hi : (⟨p, i⟩ : A.D.Γ) ∈ L.ΓE
  · rw [Set.indicator_of_mem hi, not_ne_iff.mp (fun hn => hv ⟨i, hi, hn⟩), smul_zero]
  · rw [Set.indicator_of_notMem hi, smul_zero]

private def forget (A : CoefficientCase.{u,v,w,r} F) (y : Σ p, A.C.proper.Fibre p) :
    A.C.proper.Pair := y.2.val.1

private theorem forget_inj (A : CoefficientCase.{u,v,w,r} F) : Function.Injective (forget A) := by
  rintro ⟨p, ⟨⟨x, i⟩, hi⟩⟩ ⟨q, ⟨⟨y, j⟩, hj⟩⟩ h
  change x = y at h
  subst y
  have he : (⟨p, i⟩ : A.D.ΔE) = ⟨q, j⟩ := Option.some.inj (hi.symm.trans hj)
  cases he
  rfl

private theorem proper_eval (p : A.ζ.Part A.V) :
    L.pairing W p (A.C.properSum orbital p) =
      ∑ x ∈ (A.C.lowerFibre orbital p).support, L.properWeighted W (forget A ⟨p, x⟩) := by
  simp only [properSum, CoefficientFibre.proper, Finsupp.linearCombination_apply, Finsupp.sum,
    map_sum, map_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  unfold properWeighted forget
  dsimp only
  rw [x.property]
  dsimp only
  rw [L.row, mul_left_comm, ← mul_assoc]
  rfl

private theorem identity_eval (h : A.G.toMultipleGroup.IsQuasiSplit) (p : A.ζ.Part A.V) :
    L.pairing W p ((A.D.B p).repr.symm (A.C.residualCoordinates orbital p)) =
      ∑ j ∈ (A.C.residualCoordinates orbital p).support,
        A.C.b h ⟨p, j⟩ * L.transferred W ⟨p, j⟩ := by
  simp only [Module.Basis.repr_symm_apply, Finsupp.linearCombination_apply, Finsupp.sum,
    map_sum, map_smul, smul_eq_mul, L.row, CoefficientFamilies.b]

private theorem endoscopic_eval (hc : A.C.Covers orbital L.ΓE L.ΔE) (p : A.ζ.Part A.V) :
    L.pairing W p (A.C.properSum orbital p + if A.G.toMultipleGroup.IsQuasiSplit then
      (A.D.B p).repr.symm (A.C.residualCoordinates orbital p) else 0) =
      ∑ i ∈ (A.C.endoscopicCoordinates orbital p).support, A.C.aEnd ⟨p, i⟩ * W ⟨p, i⟩ := by
  have he : (A.D.A p).repr (A.C.properSum orbital p + if A.G.toMultipleGroup.IsQuasiSplit then
      (A.D.B p).repr.symm (A.C.residualCoordinates orbital p) else 0) =
      A.C.endoscopicCoordinates orbital p := by
    simp only [endoscopicCoordinates, endoscopicCoeff, decide_eq_true_eq]
  rw [pairing, LinearMap.comp_apply, LinearEquiv.coe_coe, he,
    Finsupp.linearCombination_apply, Finsupp.sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Set.indicator_of_mem (hc.2.1 ⟨p, i⟩ (Finsupp.mem_support_iff.mp hi))]
  rfl

private theorem inactive {p : A.ζ.Part A.V} (ha : A.C.invariant orbital p = 0)
    (hl : A.C.lowerFibre orbital p = 0) :
    A.C.residualCoordinates orbital p = 0 ∧ A.C.endoscopicCoordinates orbital p = 0 := by
  simp [endoscopicCoordinates, endoscopicCoeff, residualCoordinates, stableCoeff,
    CoefficientFibre.residual, properSum, CoefficientFibre.proper, ha, hl]

private def captures (s : Finset (A.ζ.Part A.V)) : Prop :=
  ∀ p, L.sees W p → p ∉ s →
    A.C.invariant orbital p = 0 ∧ A.C.lowerFibre orbital p = 0

private theorem exists_parts (hs : A.C.FormSupport orbital) (hw : L.WeightedSupport W) :
    ∃ s, L.captures W s := by
  have hi := hw _ hs.1
  have hl := hw _ (properExpansion A.C orbital hs.2.1 hs.2.2).1
  refine ⟨(hi.union hl).toFinset, ?_⟩
  intro p hv hp
  exact ⟨not_ne_iff.mp fun h => hp ((hi.union hl).mem_toFinset.mpr (.inl ⟨h, hv⟩)),
    not_ne_iff.mp fun h => hp ((hi.union hl).mem_toFinset.mpr (.inr ⟨h, hv⟩))⟩

variable {s : Finset (A.ζ.Part A.V)}

private theorem sum_proper (hs : L.captures W s) :
    (Function.support (L.properWeighted W)).Finite ∧
    (∑ᶠ x, L.properWeighted W x) = ∑ p ∈ s, L.pairing W p (A.C.properSum orbital p) := by
  simp_rw [L.proper_eval W]
  apply collect s (fun p => (A.C.lowerFibre orbital p).support) (forget A) (forget_inj A)
  intro x hx
  unfold properWeighted at hx
  dsimp only at hx
  cases he : (A.C.proper.aux x.1).image x.2 with
  | none => simp [he] at hx
  | some d =>
    obtain ⟨p, i⟩ := d
    rw [he] at hx
    have hv := L.visible W (p := p) (j := i) (right_ne_zero_of_mul hx)
    let y : A.C.proper.Fibre p := ⟨⟨x, i⟩, he⟩
    have hy : A.C.lowerFibre orbital p y ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hx)
    refine ⟨p, ?_, y, Finsupp.mem_support_iff.mpr hy, rfl⟩
    by_contra hp
    exact hy (by rw [(hs p hv hp).2]; rfl)

private theorem sum_identity (hs : L.captures W s) (hc : A.C.Covers orbital L.ΓE L.ΔE)
    (h : A.G.toMultipleGroup.IsQuasiSplit) (hb : ∀ δ ∈ L.ΔE, δ ∉ L.Δ → A.C.b h δ = 0) :
    (Function.support fun δ => A.C.b h δ * L.transferred W δ).Finite ∧
    L.identityWeighted W h =
      ∑ p ∈ s, L.pairing W p ((A.D.B p).repr.symm (A.C.residualCoordinates orbital p)) := by
  have hδ : ∀ δ, A.C.b h δ ≠ 0 → δ ∈ L.Δ := by
    intro δ hd
    by_contra hn
    exact hd (hb δ (hc.2.2 h δ hd) hn)
  rw [identityWeighted, restrict _ _ _ hδ]
  simp_rw [L.identity_eval W h]
  apply collect s (fun p => (A.C.residualCoordinates orbital p).support) id Function.injective_id
  rintro ⟨p, j⟩ hx
  have hy : A.C.residualCoordinates orbital p j ≠ 0 := left_ne_zero_of_mul hx
  refine ⟨p, ?_, j, Finsupp.mem_support_iff.mpr hy, rfl⟩
  by_contra hp
  obtain ⟨ha, hl⟩ := hs p (L.visible W (j := j) (right_ne_zero_of_mul hx)) hp
  exact hy (by rw [(inactive ha hl).1]; rfl)

private theorem sum_endoscopic (hs : L.captures W s) (hc : A.C.Covers orbital L.ΓE L.ΔE) :
    (Function.support fun γ => A.C.aEnd γ * W γ).Finite ∧
    L.endoscopicWeighted W = ∑ p ∈ s, L.pairing W p
      (A.C.properSum orbital p + if A.G.toMultipleGroup.IsQuasiSplit then
        (A.D.B p).repr.symm (A.C.residualCoordinates orbital p) else 0) := by
  rw [endoscopicWeighted, restrict _ A.C.aEnd _ hc.2.1]
  simp_rw [L.endoscopic_eval W hc]
  apply collect s (fun p => (A.C.endoscopicCoordinates orbital p).support) id Function.injective_id
  rintro ⟨p, i⟩ hx
  have hy : A.C.endoscopicCoordinates orbital p i ≠ 0 := left_ne_zero_of_mul hx
  refine ⟨p, ?_, i, Finsupp.mem_support_iff.mpr hy, rfl⟩
  by_contra hp
  obtain ⟨ha, hl⟩ := hs p ⟨i, hc.2.1 ⟨p, i⟩ hy, right_ne_zero_of_mul hx⟩ hp
  exact hy (by rw [(inactive ha hl).2]; rfl)

private theorem ordinary (hc : A.C.Covers orbital L.ΓE L.ΔE)
    (h : A.G.toMultipleGroup.IsQuasiSplit) (ha : ∀ γ, A.C.a γ ≠ 0 → γ ∈ L.Γ) :
    L.endoscopicWeighted W = ∑ᶠ γ ∈ L.Γ, A.C.a γ * W γ := by
  rw [endoscopicWeighted, restrict _ A.C.aEnd _ hc.2.1, restrict _ _ _ ha]
  have he (p) : A.C.endoscopicCoordinates orbital p = A.C.invariant orbital p := by
    simp [endoscopicCoordinates, endoscopicCoeff, h, residualCoordinates, stableCoeff,
      CoefficientFibre.residual, add_comm (A.C.properSum orbital p)]
  simp only [aEnd, he, a]

end OrbitalLevis

open OrbitalLevis

theorem leviWeightedTerms : LeviWeightedTermsStatement.{u,v,w,r} := by
  intro F _ _ A L W
  refine ⟨fun δ => ?_, ?_, ?_⟩
  · simp only [transferred, Finsupp.linearCombination_apply, Finsupp.sum, smul_eq_mul]
  · rintro ⟨X, hX, hm⟩ P hp
    apply (hp X hX).subset
    rintro p ⟨h, i, hi, hw⟩
    exact ⟨h, hm ⟨p, i⟩ hi hw⟩
  · intro hf hw hc hb
    obtain ⟨s, hs⟩ := L.exists_parts W hf hw
    obtain ⟨fp, ep⟩ := L.sum_proper W hs
    obtain ⟨fe, ee⟩ := L.sum_endoscopic W hs hc
    have hi (h) := L.sum_identity W hs hc h (hb h)
    refine ⟨fp, fun h => (hi h).1, fe, ?_, L.ordinary W hc⟩
    rw [ep, ee]
    by_cases h : A.G.toMultipleGroup.IsQuasiSplit
    · simp only [h, dite_true, ite_true, (hi h).2, map_add, Finset.sum_add_distrib]
    · simp only [h, dite_false, ite_false, add_zero]

end Langlands.Stabilization.Geometric
