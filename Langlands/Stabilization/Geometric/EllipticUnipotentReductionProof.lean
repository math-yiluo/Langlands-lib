import Langlands.Stabilization.Geometric.EllipticUnipotentReduction
import Langlands.Stabilization.Geometric.Descent.SL2Pair.ModelInduction

/-!
# Proof of the reduction of the elliptic forms (STF III, Lemma 2.1)

J. Arthur, *A stable trace formula III. Proof of the main theorems* (2003), Lemma 2.1,
pp. 16–18. The theorems `endoscopicEllipticReduction` and `stableEllipticReduction` prove
parts (a) and (b), `EndoscopicEllipticReductionStatement` and
`StableEllipticReductionStatement`, and `ellipticUnipotentReduction` proves their conjunction
`EllipticUnipotentReductionStatement`. As in Arthur's proof, the elliptic forms are expanded
over the extended elliptic sets at `V`, the terms that are not central translates vanish by the
hypothesis from STF II Proposition 2.1, and the remaining terms are reindexed by the pairs
`(z, α)` of a central element and a unipotent element.
-/

open Langlands.Global

universe u v w r v₁ w₁ r₁

namespace Langlands.Stabilization.Geometric

open GlobalCentralTorus GlobalCentralTorus.UnramifiedProduct DistributionBasis

/-- Reindexing a finite sum over `E` by injective pairs `(y, a)`, when the summand vanishes off
the image. -/
theorem finsum_mem_eq_finsum_finsum_mem {X Y U : Type*} (t : Y → U → X) (E : Set X)
    (W : Set U) (Φ : X → ℂ)
    (ht : ∀ y y' a a', a ∈ W → a' ∈ W → t y a = t y' a' → y = y' ∧ a = a')
    (hmem : ∀ y, ∀ a ∈ W, t y a ∈ E)
    (hzero : ∀ x ∈ E, (∀ y, ∀ a ∈ W, t y a ≠ x) → Φ x = 0)
    (hfin : (E ∩ Function.support Φ).Finite) :
    ∑ᶠ x ∈ E, Φ x = ∑ᶠ y, ∑ᶠ a ∈ W, Φ (t y a) := by
  classical
  let g : Y × U → X := fun p => t p.1 p.2
  have hinj : Set.InjOn g (Set.univ ×ˢ W) := by
    rintro ⟨y, a⟩ ⟨-, ha⟩ ⟨y', a'⟩ ⟨-, ha'⟩ hya
    obtain ⟨rfl, rfl⟩ := ht y y' a a' ha ha' hya
    rfl
  have h1 : ∑ᶠ x ∈ E, Φ x = ∑ᶠ x ∈ g '' (Set.univ ×ˢ W), Φ x := by
    apply finsum_mem_inter_support_eq
    ext x
    constructor
    · rintro ⟨hx, hΦ⟩
      refine ⟨?_, hΦ⟩
      by_contra hcon
      exact hΦ (hzero x hx fun y a ha hya => hcon ⟨(y, a), ⟨Set.mem_univ _, ha⟩, hya⟩)
    · rintro ⟨⟨⟨y, a⟩, ⟨-, ha⟩, rfl⟩, hΦ⟩
      exact ⟨hmem y a ha, hΦ⟩
  rw [h1, finsum_mem_image hinj]
  have hfin' : (Function.support fun p : Y × U => if p.2 ∈ W then Φ (t p.1 p.2) else 0).Finite := by
    have hs : ((Set.univ ×ˢ W) ∩ g ⁻¹' (E ∩ Function.support Φ)).Finite :=
      Set.Finite.of_finite_image (hfin.subset (Set.image_subset_iff.mpr fun p hp => hp.2))
        (hinj.mono Set.inter_subset_left)
    apply hs.subset
    intro p hp
    rw [Function.mem_support] at hp
    by_cases hpW : p.2 ∈ W
    · simp only [hpW, ↓reduceIte] at hp
      exact ⟨⟨Set.mem_univ _, hpW⟩, hmem p.1 p.2 hpW, hp⟩
    · simp [hpW] at hp
  rw [finsum_mem_def]
  have h2 : (Set.univ ×ˢ W).indicator (fun p : Y × U => Φ (g p)) =
      fun p : Y × U => if p.2 ∈ W then Φ (t p.1 p.2) else 0 := by
    funext p
    simp [Set.indicator, g]
  rw [h2, finsum_curry _ hfin']
  refine finsum_congr fun y => ?_
  rw [finsum_mem_def]
  rfl

/-- Subtraction of two sums over a set with finitely many nonzero terms each. -/
theorem finsum_mem_sub_of_finite {X : Type*} {s : Set X} {f g : X → ℂ}
    (hf : (s ∩ Function.support f).Finite) (hg : (s ∩ Function.support g).Finite) :
    ∑ᶠ x ∈ s, (f x - g x) = (∑ᶠ x ∈ s, f x) - ∑ᶠ x ∈ s, g x := by
  rw [finsum_mem_def, finsum_mem_def, finsum_mem_def, ← finsum_sub_distrib]
  · exact finsum_congr fun x => congrFun (Set.indicator_sub s f g) x
  · change (Function.support (s.indicator f)).Finite
    rwa [Set.support_indicator]
  · change (Function.support (s.indicator g)).Finite
    rwa [Set.support_indicator]

/-- Lemma 2.1(a) of STF III:
`I^E_ell(f,S) - I_ell(f,S) = Σ_{z ∈ Z(G)^-_{V,o}} (I^E_{z,unip}(f,S) - I_{z,unip}(f,S))`. -/
theorem endoscopicEllipticReduction :
    EndoscopicEllipticReductionStatement.{u,v,w,r,v₁,w₁,r₁} := by
  intro F _ _ G Z ζ _ V S TV DV TS DS P I C CV Q hT J u f hΓ hnc hc hfinA hfinB hfinA' hfinB'
  classical
  have hsub := CV.extended_of_elliptic
  let Φ : DV.Γ → ℂ := fun e =>
    (I.aEndEllS C u e - DV.Γell.indicator (I.aEllS C u) e) * DV.invariant e f
  have hfinB₁ : (CV.ΓEell ∩ Function.support fun e =>
      DV.Γell.indicator (I.aEllS C u) e * DV.invariant e f).Finite := by
    apply hfinB.subset
    rintro e ⟨-, hne⟩
    by_cases h : e ∈ DV.Γell
    · rw [Function.mem_support, Set.indicator_of_mem h] at hne
      exact ⟨h, hne⟩
    · rw [Function.mem_support, Set.indicator_of_notMem h, zero_mul] at hne
      exact absurd rfl hne
  have hL : I.endoscopicEllipticForm C CV u f - I.ellipticForm C u f =
      ∑ᶠ e ∈ CV.ΓEell, Φ e := by
    have hB : I.ellipticForm C u f = ∑ᶠ e ∈ CV.ΓEell,
        DV.Γell.indicator (I.aEllS C u) e * DV.invariant e f := by
      unfold Indexed.ellipticForm
      rw [finsum_mem_def, finsum_mem_def]
      refine finsum_congr fun e => ?_
      by_cases he : e ∈ DV.Γell
      · rw [Set.indicator_of_mem he, Set.indicator_of_mem (hsub he),
          Set.indicator_of_mem he]
      · rw [Set.indicator_of_notMem he]
        by_cases he' : e ∈ CV.ΓEell
        · rw [Set.indicator_of_mem he', Set.indicator_of_notMem he, zero_mul]
        · rw [Set.indicator_of_notMem he']
    rw [hB, Indexed.endoscopicEllipticForm, ← finsum_mem_sub_of_finite hfinA hfinB₁]
    exact finsum_mem_congr rfl fun e _ => (sub_mul _ _ _).symm
  rw [hL, finsum_mem_eq_finsum_finsum_mem J.translate CV.ΓEell CV.ΓEunip Φ
    (fun z z' α α' hα hα' e => J.translate_injective z z' α α' hα.2 hα'.2 e)
    (fun z α hα => (hΓ z α hα.2).mpr hα.1) ?hzero ?hfin]
  · refine finsum_congr fun z => ?_
    set fz := Q.classTranslate TV hT z f
    have hΦz : ∀ α ∈ CV.ΓEunip, Φ (J.translate z α) =
        I.aEndUnipS C u α * DV.invariant α fz -
          DV.Γell.indicator (I.aUnipS C u) α * DV.invariant α fz := by
      intro α hα
      change (I.aEndEllS C u (J.translate z α) -
        DV.Γell.indicator (I.aEllS C u) (J.translate z α)) * DV.invariant (J.translate z α) f = _
      rw [hc z α hα, J.invariant_translate z α f hα.2, sub_mul]
    have hU : I.translateUnipotentForm C Q hT u z f = ∑ᶠ α ∈ CV.ΓEunip,
        DV.Γell.indicator (I.aUnipS C u) α * DV.invariant α fz := by
      unfold Indexed.translateUnipotentForm Indexed.unipotentForm
      rw [finsum_mem_def, finsum_mem_def]
      refine finsum_congr fun α => ?_
      by_cases h1 : α ∈ DV.ΓellUnip
      · have h2 : α ∈ CV.ΓEunip := ⟨hsub h1.1, h1.2⟩
        rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2, Set.indicator_of_mem h1.1]
      · rw [Set.indicator_of_notMem h1]
        by_cases h2 : α ∈ CV.ΓEunip
        · have h3 : α ∉ DV.Γell := fun h3 => h1 ⟨h3, h2.2⟩
          rw [Set.indicator_of_mem h2, Set.indicator_of_notMem h3, zero_mul]
        · rw [Set.indicator_of_notMem h2]
    have hfinU : (CV.ΓEunip ∩ Function.support fun α =>
        DV.Γell.indicator (I.aUnipS C u) α * DV.invariant α fz).Finite := by
      apply (hfinB' z).subset
      rintro α ⟨hα, hne⟩
      by_cases h : α ∈ DV.Γell
      · rw [Function.mem_support, Set.indicator_of_mem h] at hne
        exact ⟨⟨h, hα.2⟩, hne⟩
      · rw [Function.mem_support, Set.indicator_of_notMem h, zero_mul] at hne
        exact absurd rfl hne
    rw [finsum_mem_congr rfl hΦz, finsum_mem_sub_of_finite (hfinA' z) hfinU, ← hU]
    rfl
  case hzero =>
    intro e he hne
    by_cases hcen : J.IsCentral e
    · obtain ⟨z, α, hα, rfl⟩ := hcen
      exact absurd rfl (hne z α ⟨(hΓ z α hα).mp he, hα⟩)
    · change (I.aEndEllS C u e - DV.Γell.indicator (I.aEllS C u) e) * DV.invariant e f = 0
      rw [hnc e he hcen, sub_self, zero_mul]
  case hfin =>
    apply (hfinA.union hfinB₁).subset
    rintro e ⟨he, hne⟩
    by_contra hcon
    simp only [Set.mem_union, Set.mem_inter_iff, Function.mem_support, not_or, not_and,
      not_not] at hcon
    apply hne
    change (I.aEndEllS C u e - DV.Γell.indicator (I.aEllS C u) e) * DV.invariant e f = 0
    rw [sub_mul, hcon.1 he, hcon.2 he, sub_self]

/-- Lemma 2.1(b) of STF III: for quasisplit `G` and unstable `f`,
`S^G_ell(f,S) = Σ_{z ∈ Z(G)^-_{V,o}} S^G_{z,unip}(f,S)`. -/
theorem stableEllipticReduction :
    StableEllipticReductionStatement.{u,v,w,r,v₁,w₁,r₁} := by
  intro F _ _ G Z ζ _ V S TV DV TS DS P I C CV Q hT J h u f hf hΔ hnc hc hfin
  classical
  have hstab : ∀ d ∈ DV.Δ, DV.endoscopic d f = 0 := fun d hd => LinearMap.mem_ker.mp (hd hf)
  unfold Indexed.stableEllipticForm
  rw [finsum_mem_eq_finsum_finsum_mem J.translateE CV.ΔEell CV.ΔEunip
    (fun d => I.bEllS C h u d * DV.endoscopic d f)
    (fun z z' β β' hβ hβ' e => J.translateE_injective z z' β β' hβ.2 hβ'.2 e)
    (fun z β hβ => (hΔ z β hβ.2).mpr hβ.1) ?hzero hfin]
  · refine finsum_congr fun z => ?_
    unfold Indexed.translateStableUnipotentForm Indexed.stableUnipotentForm
    refine finsum_mem_congr rfl fun β hβ => ?_
    by_cases hd : J.translateE z β ∈ DV.Δ
    · have h0 := hstab _ hd
      rw [h0, mul_zero, ← J.endoscopic_translateE z β f hβ.2, h0, mul_zero]
    · rw [hc z β hβ hd, J.endoscopic_translateE z β f hβ.2]
  case hzero =>
    intro d hd hne
    by_cases hdΔ : d ∈ DV.Δ
    · rw [hstab d hdΔ, mul_zero]
    · by_cases hcen : J.IsCentralE d
      · obtain ⟨z, β, hβ, rfl⟩ := hcen
        exact absurd rfl (hne z β ⟨(hΔ z β hβ).mp hd, hβ⟩)
      · rw [hnc d hd hdΔ hcen, zero_mul]

/-- Lemma 2.1 of STF III, parts (a) and (b). -/
theorem ellipticUnipotentReduction :
    EllipticUnipotentReductionStatement.{u,v,w,r,v₁,w₁,r₁} :=
  ⟨endoscopicEllipticReduction, stableEllipticReduction⟩

end Langlands.Stabilization.Geometric
