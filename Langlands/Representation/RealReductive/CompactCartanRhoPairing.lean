import Langlands.Representation.RealReductive.CompactCartanCorootEvaluation
import Langlands.Representation.RealReductive.CompactCartanKCasimirValue
import Langlands.Representation.RealReductive.CompactCartanShiftCasimir

/-! # Half sums at compact coroots -/

noncomputable section

set_option autoImplicit false

universe u v

namespace Langlands.RealReductive.RealReductiveGroup

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)
  {𝔱 : LieSubalgebra ℝ R.lieAlgebra} {Δ : Set (𝔱 →ₗ[ℝ] ℂ)}
  {α : 𝔱 →ₗ[ℝ] ℂ}

local notation "W" => (𝔱 →ₗ[ℝ] ℂ)
local notation "cα" => R.compactCartanCorootEvaluation α
local notation "sα" => R.compactCartanReflectWeight α

open private exists_isSl2Triple_ellipticCartan lie_normalizedCartanCoroot from
  Langlands.Representation.RealReductive.EllipticCartanRootAlgebra

/-- The positive roots sent outside the given positive root set by reflection. -/
def compactCartanReflectionInversions (α : W) (P : Finset W) : Finset W := by
  classical
  exact P.filter fun β => R.compactCartanReflectWeight α β ∉ P

theorem mem_compactCartanReflectionInversions {P : Finset W} {β : W} :
    β ∈ R.compactCartanReflectionInversions α P ↔ β ∈ P ∧ sα β ∉ P := by
  classical
  simp [compactCartanReflectionInversions]

/-- The coroot evaluation on a positive root sum comes from the inversions.
On the other positive roots the reflection pairs opposite evaluations. -/
theorem compactCartanCorootEvaluation_sum_eq_sum_inversions (h𝔱 : R.IsCompactCartan 𝔱)
    (hα : R.IsRoot 𝔱 α) (P : Finset W) :
    cα (∑ β ∈ P, β) = ∑ β ∈ R.compactCartanReflectionInversions α P, cα β := by
  classical
  have hss := R.compactCartanReflectWeight_involutive h𝔱 hα
  have hcancel : (∑ β ∈ P.filter (fun β => sα β ∈ P), cα β) = 0 := by
    refine Finset.sum_involution (fun β _ => sα β) ?_ ?_ ?_ (fun β _ => hss β)
    · intro β _
      rw [R.compactCartanCorootEvaluation_reflectWeight h𝔱 hα, add_neg_cancel]
    · intro β _ hne he
      have h := R.compactCartanCorootEvaluation_reflectWeight h𝔱 hα β
      rw [he] at h
      exact hne (by linarith)
    · intro β hβ
      rw [Finset.mem_filter] at hβ ⊢
      exact ⟨hβ.2, by rw [hss β]; exact hβ.1⟩
  rw [map_sum, ← Finset.sum_filter_add_sum_filter_not P (fun β => sα β ∈ P),
    hcancel, zero_add]
  rfl

private theorem chamberValue_reflect (p : W →ₗ[ℝ] ℝ) (β : W) :
    p (sα β) = p β - cα β * p α := by
  rw [R.compactCartanReflectWeight_apply, map_sub, map_smul, smul_eq_mul]

private theorem corootEvaluation_pos_of_mem_inversions {P : Finset W} {Q : W → Prop}
    {p : W →ₗ[ℝ] ℝ} (hP : ∀ β, β ∈ P ↔ Q β ∧ 0 < p β)
    (href : ∀ β, Q β → Q (sα β)) (hα : α ∈ P) {β : W}
    (hβ : β ∈ R.compactCartanReflectionInversions α P) : 0 < cα β := by
  obtain ⟨hβP, hβs⟩ := R.mem_compactCartanReflectionInversions.mp hβ
  obtain ⟨hβQ, hβp⟩ := (hP β).mp hβP
  have hle : p (sα β) ≤ 0 := le_of_not_gt fun h => hβs ((hP _).mpr ⟨href β hβQ, h⟩)
  rw [R.chamberValue_reflect p β] at hle
  by_contra! h
  have hm := mul_nonpos_of_nonpos_of_nonneg h ((hP α).mp hα).2.le
  linarith

private theorem isRoot_and_isCompactRoot_sub_of_corootEvaluation_pos
    (hI : R.IsInnerType) (h𝔱 : R.IsCompactCartan 𝔱) {β : W}
    (hα : R.IsCompactRoot 𝔱 α) (hβ : R.IsRoot 𝔱 β) (hne : β ≠ α)
    (hpos : 0 < cα β) :
    R.IsRoot 𝔱 (β - α) ∧ (R.IsCompactRoot 𝔱 β → R.IsCompactRoot 𝔱 (β - α)) := by
  obtain ⟨E, _, F, hF, ht⟩ := exists_isSl2Triple_ellipticCartan R hI h𝔱.isEllipticCartan hα.1
  obtain ⟨Y, hY, hY₀⟩ := (R.rootSpace 𝔱 β).ne_bot_iff.mp hβ.2
  let H := R.corootVector 𝔱 α
  let m : ℂ := (2 / α H) * β H
  have hm : 0 < m.re := by
    simpa only [R.compactCartanCorootEvaluation_eq_re_normalized h𝔱 hα.1] using hpos
  have hFY : ⁅F, Y⁆ ≠ 0 := by
    intro hz
    have hp : ht.symm.HasPrimitiveVectorWith Y (-m) := by
      refine ⟨hY₀, ?_, hz⟩
      rw [neg_lie, lie_normalizedCartanCoroot R hY, neg_smul]
    obtain ⟨n, hn⟩ := hp.exists_nat
    have hre := congrArg Complex.re hn
    simp only [Complex.neg_re, Complex.natCast_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hbracket : ⁅F, Y⁆ ∈ R.rootSpace 𝔱 (β - α) := by
    change ⁅F, Y⁆ ∈ R.cartanRootSpace 𝔱 (β - α)
    simpa only [sub_eq_add_neg, add_comm] using R.lie_mem_cartanRootSpace_add hF hY
  have hroot : R.IsRoot 𝔱 (β - α) :=
    ⟨sub_ne_zero.mpr hne, (R.rootSpace 𝔱 (β - α)).ne_bot_iff.mpr ⟨_, hbracket, hFY⟩⟩
  refine ⟨hroot, fun hβc => ⟨hroot, ?_⟩⟩
  have hspan : R.rootSpace 𝔱 (β - α) = ℂ ∙ ⁅F, Y⁆ :=
    eq_span_singleton_of_mem_of_finrank_eq_one
      (R.finrank_cartanRootSpace_eq_one h𝔱.isThetaStableCartan hroot) hbracket hFY
  have hαneg := (R.isCompactRoot_neg_iff h𝔱 α).mpr hα
  rw [hspan]
  exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
    (R.kAlgebra.lie_mem (hαneg.2 hF) (hβc.2 hY)))

private theorem chamberValue_ne_zero_of_isRoot (h𝔱 : R.IsCompactCartan 𝔱)
    {X : 𝔱} (hX : R.IsRegularElement 𝔱 X) {β : W} (hβ : R.IsRoot 𝔱 β) :
    (β X).im ≠ 0 :=
  fun him => hX β hβ (Complex.ext (by
    simpa using (compactCartanRootNegation R 𝔱 h𝔱 β hβ).1 X) (by simpa using him))

private theorem root_ne_double_of_isRoot (h𝔱 : R.IsCompactCartan 𝔱)
    {β : W} (hα : R.IsRoot 𝔱 α) (hβ : R.IsRoot 𝔱 β) : β ≠ (2 : ℝ) • α := by
  intro he
  rcases R.hasReducedCartanRoots h𝔱.isThetaStableCartan hα hβ he with h | h
  · have hs : α + α = α + 0 := by simpa [two_smul, h] using he.symm
    exact hα.1 (add_left_cancel hs)
  · have hs : ((2 : ℝ) + 1) • α = 0 := by
      rw [add_smul, one_smul, ← he, h, neg_add_cancel]
    exact hα.1 ((smul_eq_zero.mp hs).resolve_left (by norm_num))

private theorem corootEvaluation_sum_eq_two_of_isSimpleRoot (h𝔱 : R.IsCompactCartan 𝔱)
    (hα : R.IsRoot 𝔱 α) {P : Finset W} {Q : W → Prop} {p : W →ₗ[ℝ] ℝ}
    (hP : ∀ β, β ∈ P ↔ Q β ∧ 0 < p β) (hroot : ∀ β, Q β → R.IsRoot 𝔱 β)
    (hreg : ∀ β, Q β → p β ≠ 0) (hneg : ∀ β, Q β → Q (-β))
    (href : ∀ β, Q β → Q (sα β))
    (hsub : ∀ β, Q β → β ≠ α → 0 < cα β → Q (β - α))
    (hs : IsSimpleRoot (P : Set W) α) : cα (∑ β ∈ P, β) = 2 := by
  classical
  let I := R.compactCartanReflectionInversions α P
  have hαp := ((hP α).mp hs.1).2
  have hαs := R.compactCartanReflectWeight_self h𝔱 hα
  have hss := R.compactCartanReflectWeight_involutive h𝔱 hα
  have hIα : α ∈ I := R.mem_compactCartanReflectionInversions.mpr ⟨hs.1, by
    rw [hαs]
    intro hn
    have hp := ((hP (-α)).mp hn).2
    rw [map_neg] at hp
    linarith⟩
  have hI : I = {α} := by
    refine Finset.eq_singleton_iff_unique_mem.mpr ⟨hIα, ?_⟩
    by_contra! h
    let J := I.erase α
    have hJ : J.Nonempty := by
      obtain ⟨β, hβ, hne⟩ := h
      exact ⟨β, Finset.mem_erase.mpr ⟨hne, hβ⟩⟩
    obtain ⟨β, hβJ, hmin⟩ := J.exists_min_image p hJ
    obtain ⟨hβne, hβI⟩ := Finset.mem_erase.mp hβJ
    obtain ⟨hβP, hsβP⟩ := R.mem_compactCartanReflectionInversions.mp hβI
    obtain ⟨hβQ, hβp⟩ := (hP β).mp hβP
    let γ := -sα β
    have hsβQ := href β hβQ
    have hsβp : p (sα β) < 0 :=
      lt_of_le_of_ne (le_of_not_gt fun h => hsβP ((hP _).mpr ⟨hsβQ, h⟩)) (hreg _ hsβQ)
    have hγp : p γ = -p (sα β) := map_neg p _
    have hγQ : Q γ := hneg _ hsβQ
    have hsγ : sα γ = -β := by
      change sα (-sα β) = -β
      rw [map_neg, hss β]
    have hγne : γ ≠ α := by
      intro he
      apply hβne
      have hnegEq : -β = -α := hsγ.symm.trans ((congrArg sα he).trans hαs)
      exact neg_injective hnegEq
    have hγJ : γ ∈ J := Finset.mem_erase.mpr ⟨hγne,
      R.mem_compactCartanReflectionInversions.mpr ⟨(hP γ).mpr ⟨hγQ, by linarith⟩, by
        rw [hsγ]
        intro hn
        have hp := ((hP (-β)).mp hn).2
        rw [map_neg] at hp
        linarith⟩⟩
    have hβγ := hmin γ hγJ
    let δ := β - α
    have hδQ : Q δ := hsub β hβQ hβne
      (R.corootEvaluation_pos_of_mem_inversions hP href hs.1 hβI)
    have hδp : 0 < p δ := by
      by_contra! hle
      have hlt : p δ < 0 := lt_of_le_of_ne hle (hreg δ hδQ)
      have hn : -δ ∈ P := (hP _).mpr ⟨hneg δ hδQ, by rwa [map_neg, neg_pos]⟩
      exact hs.2 β hβP (-δ) hn (by dsimp [δ]; abel)
    have hsδp : p (sα δ) < 0 := by
      change p (sα (β - α)) < 0
      rw [map_sub, hαs, map_sub, map_neg]
      have hp : p δ = p β - p α := map_sub p _ _
      linarith
    have hδne : δ ≠ α := by
      intro he
      apply R.root_ne_double_of_isRoot h𝔱 hα (hroot β hβQ)
      rw [two_smul]
      exact sub_eq_iff_eq_add.mp he
    have hδJ : δ ∈ J := Finset.mem_erase.mpr ⟨hδne,
      R.mem_compactCartanReflectionInversions.mpr ⟨(hP _).mpr ⟨hδQ, hδp⟩,
        fun hn => hsδp.not_gt ((hP _).mp hn).2⟩⟩
    have hle := hmin δ hδJ
    change p β ≤ p (β - α) at hle
    rw [map_sub] at hle
    linarith
  rw [R.compactCartanCorootEvaluation_sum_eq_sum_inversions h𝔱 hα P, show
    R.compactCartanReflectionInversions α P = {α} from hI, Finset.sum_singleton]
  exact R.compactCartanCorootEvaluation_self h𝔱 hα

private theorem corootEvaluation_rho_of_simple_aux
    (h𝔱 : R.IsCompactCartan 𝔱) {X : 𝔱} (hX : R.IsRegularElement 𝔱 X)
    (hα : R.IsCompactRoot 𝔱 α) {P : Finset W} (Q : W → Prop)
    (hP : ∀ β, β ∈ P ↔ Q β ∧ 0 < (β X).im) (hroot : ∀ β, Q β → R.IsRoot 𝔱 β)
    (hneg : ∀ β, Q β → Q (-β)) (href : ∀ β, Q β → Q (sα β))
    (hsub : ∀ β, Q β → β ≠ α → 0 < cα β → Q (β - α))
    (hs : IsSimpleRoot (P : Set W) α) :
    cα (∑ β ∈ P, β) = 2 :=
  R.corootEvaluation_sum_eq_two_of_isSimpleRoot h𝔱 hα.1
    (p := Complex.imLm ∘ₗ LinearMap.applyₗ X) hP hroot
    (fun β hβ => R.chamberValue_ne_zero_of_isRoot h𝔱 hX (hroot β hβ)) hneg href hsub hs

/-- A compact root simple in the full positive system evaluates the full half sum to one. -/
theorem compactCartanCorootEvaluation_rho_of_isSimpleRoot (hI : R.IsInnerType)
    (h𝔱 : R.IsCompactCartan 𝔱) (hΔ : R.IsPositiveSystem 𝔱 Δ)
    (hα : R.IsCompactRoot 𝔱 α) (hs : IsSimpleRoot Δ α) : cα (rho Δ) = 1 := by
  have hsum := R.sum_positiveRootsFinset_eq_two_rho h𝔱 hΔ
  have hmem := fun β : W => R.mem_positiveRootsFinset h𝔱 hΔ (α := β)
  have hs' : IsSimpleRoot (R.positiveRootsFinset h𝔱 hΔ : Set W) α := by
    exact ⟨(hmem α).mpr hs.1, fun β hβ γ hγ => hs.2 β ((hmem β).mp hβ) γ ((hmem γ).mp hγ)⟩
  obtain ⟨X, hX, hΔeq⟩ := hΔ
  have he := R.corootEvaluation_rho_of_simple_aux h𝔱 hX hα (R.IsRoot 𝔱)
    (fun β => by rw [hmem β, hΔeq]; rfl) (fun _ h => h)
    (fun β hβ => (compactCartanRootNegation R 𝔱 h𝔱 β hβ).2)
    (fun _ hβ => (R.isRoot_and_isCompactRoot_reflectWeight hI h𝔱 hα hβ).1)
    (fun _ hβ hne hc => (R.isRoot_and_isCompactRoot_sub_of_corootEvaluation_pos
      hI h𝔱 hα hβ hne hc).1) hs'
  rw [hsum, map_nsmul, two_nsmul] at he
  linarith

/-- A root simple in the compact positive system evaluates the compact half sum to one. -/
theorem compactCartanCorootEvaluation_compactRho_of_isSimpleRoot (hI : R.IsInnerType)
    (h𝔱 : R.IsCompactCartan 𝔱) (hΔ : R.IsPositiveSystem 𝔱 Δ)
    (hs : IsSimpleRoot (R.compactPositiveRoots Δ) α) :
    cα (rho (R.compactPositiveRoots Δ)) = 1 := by
  have hα : R.IsCompactRoot 𝔱 α := hs.1.2
  have hsum := R.sum_compactPositiveRootsFinset_eq_two_rho h𝔱 hΔ
  have hmem := fun β : W => R.mem_compactPositiveRootsFinset h𝔱 hΔ (α := β)
  have hs' : IsSimpleRoot (R.compactPositiveRootsFinset h𝔱 hΔ : Set W) α := by
    exact ⟨(hmem α).mpr hs.1, fun β hβ γ hγ => hs.2 β ((hmem β).mp hβ) γ ((hmem γ).mp hγ)⟩
  obtain ⟨X, hX, hΔeq⟩ := hΔ
  have he := R.corootEvaluation_rho_of_simple_aux h𝔱 hX hα (R.IsCompactRoot 𝔱)
    (fun β => by
      rw [hmem β]
      change (β ∈ Δ ∧ R.IsCompactRoot 𝔱 β) ↔ _
      rw [hΔeq]
      exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨h.1.1, h.2⟩, h.1⟩⟩)
    (fun _ h => h.1)
    (fun β hβ => (R.isCompactRoot_neg_iff h𝔱 β).mpr hβ)
    (fun _ hβ => (R.isRoot_and_isCompactRoot_reflectWeight hI h𝔱 hα hβ.1).2 hβ)
    (fun _ hβ hne hc =>
      (R.isRoot_and_isCompactRoot_sub_of_corootEvaluation_pos hI h𝔱 hα hβ.1 hne hc).2 hβ) hs'
  rw [hsum, map_nsmul, two_nsmul] at he
  linarith

/-- A compact positive root decomposable in the full positive system evaluates the full
half sum to at least two. -/
theorem two_le_compactCartanCorootEvaluation_rho_of_not_isSimpleRoot (hI : R.IsInnerType)
    (h𝔱 : R.IsCompactCartan 𝔱) (hΔ : R.IsPositiveSystem 𝔱 Δ)
    (hα : R.IsCompactRoot 𝔱 α) (hαΔ : α ∈ Δ) (hs : ¬ IsSimpleRoot Δ α) :
    2 ≤ cα (rho Δ) := by
  classical
  have hdec : ∃ β ∈ Δ, ∃ γ ∈ Δ, α = β + γ := by
    by_contra! h
    exact hs ⟨hαΔ, h⟩
  obtain ⟨β, hβΔ, γ, hγΔ, hαsum⟩ := hdec
  let P := R.positiveRootsFinset h𝔱 hΔ
  let I := R.compactCartanReflectionInversions α P
  have hroot := fun δ hδ => IsPositiveSystem.isRoot R 𝔱 hΔ (α := δ) hδ
  have hsum := R.sum_positiveRootsFinset_eq_two_rho h𝔱 hΔ
  have hmem := fun δ : W => R.mem_positiveRootsFinset h𝔱 hΔ (α := δ)
  obtain ⟨X, _, hΔeq⟩ := hΔ
  let p : W →ₗ[ℝ] ℝ := Complex.imLm ∘ₗ LinearMap.applyₗ X
  have hP (δ : W) : δ ∈ P ↔ R.IsRoot 𝔱 δ ∧ 0 < p δ := by rw [hmem δ, hΔeq]; rfl
  have hp (δ : W) (hδ : δ ∈ Δ) : 0 < p δ := ((hP δ).mp ((hmem δ).mpr hδ)).2
  have hαp := hp α hαΔ
  have hβp := hp β hβΔ
  have hγp := hp γ hγΔ
  have hpadd : p α = p β + p γ := by rw [hαsum, map_add]
  have hcα := R.compactCartanCorootEvaluation_self h𝔱 hα.1
  have hcadd : 2 = cα β + cα γ := calc
    2 = cα α := hcα.symm
    _ = cα β + cα γ := by simpa only [map_add] using congrArg cα hαsum
  have hαI : α ∈ I := R.mem_compactCartanReflectionInversions.mpr
    ⟨(hmem α).mpr hαΔ, by
      rw [R.compactCartanReflectWeight_self h𝔱 hα.1]
      intro hn
      have h := ((hP (-α)).mp hn).2
      rw [map_neg] at h
      linarith⟩
  have hinv (δ : W) (hδ : δ ∈ Δ) (hlt : p δ < p α) (hc : 1 ≤ cα δ) : δ ∈ I := by
    refine R.mem_compactCartanReflectionInversions.mpr ⟨(hmem δ).mpr hδ, fun hn => ?_⟩
    have h := ((hP _).mp hn).2
    rw [R.chamberValue_reflect p δ] at h
    have hm := mul_le_mul_of_nonneg_right hc hαp.le
    rw [one_mul] at hm
    linarith
  have hbound (B : Finset W) (hB : B ⊆ I) : ∑ δ ∈ B, cα δ ≤ ∑ δ ∈ I, cα δ :=
    Finset.sum_le_sum_of_subset_of_nonneg hB (fun δ hδ _ =>
      (R.corootEvaluation_pos_of_mem_inversions hP
        (fun _ h => (R.isRoot_and_isCompactRoot_reflectWeight hI h𝔱 hα h).1)
        ((hmem α).mpr hαΔ) hδ).le)
  have htwo (δ : W) (hδ : δ ∈ I) (hδne : δ ≠ α) (hc : 2 ≤ cα δ) :
      4 ≤ ∑ ε ∈ I, cα ε := by
    have hb : ({α, δ} : Finset W) ⊆ I :=
      Finset.insert_subset_iff.mpr ⟨hαI, Finset.singleton_subset_iff.mpr hδ⟩
    have h := hbound _ hb
    rw [Finset.sum_insert (by simpa using hδne.symm), Finset.sum_singleton, hcα] at h
    linarith
  have hβlt : p β < p α := by linarith
  have hγlt : p γ < p α := by linarith
  have hβne : β ≠ α := fun he => hβlt.ne (congrArg p he)
  have hγne : γ ≠ α := fun he => hγlt.ne (congrArg p he)
  have hfour : 4 ≤ ∑ δ ∈ I, cα δ := by
    by_cases hβtwo : 2 ≤ cα β
    · exact htwo β (hinv β hβΔ hβlt (by linarith)) hβne hβtwo
    by_cases hγtwo : 2 ≤ cα γ
    · exact htwo γ (hinv γ hγΔ hγlt (by linarith)) hγne hγtwo
    obtain ⟨m, hm⟩ := R.exists_int_compactCartanCorootEvaluation_of_isRoot hI h𝔱 hα.1 (hroot β hβΔ)
    obtain ⟨n, hn⟩ := R.exists_int_compactCartanCorootEvaluation_of_isRoot hI h𝔱 hα.1 (hroot γ hγΔ)
    have hm' : m < 2 := by exact_mod_cast (show (m : ℝ) < 2 by rw [← hm]; exact not_le.mp hβtwo)
    have hn' : n < 2 := by exact_mod_cast (show (n : ℝ) < 2 by rw [← hn]; exact not_le.mp hγtwo)
    have hmn : m + n = 2 := by exact_mod_cast (by linarith : (m : ℝ) + (n : ℝ) = 2)
    have hβone : cα β = 1 := by norm_num [hm, show m = 1 by omega]
    have hγone : cα γ = 1 := by norm_num [hn, show n = 1 by omega]
    have hβI := hinv β hβΔ hβlt hβone.ge
    have hγI := hinv γ hγΔ hγlt hγone.ge
    have hβγ : β ≠ γ := by
      intro he
      apply R.root_ne_double_of_isRoot h𝔱 (hroot β hβΔ) hα.1
      rw [two_smul, hαsum, ← he]
    have hb : ({α, β, γ} : Finset W) ⊆ I := by
      simp [Finset.insert_subset_iff, hαI, hβI, hγI]
    have h := hbound _ hb
    rw [Finset.sum_insert (by simp [hβne.symm, hγne.symm]),
      Finset.sum_insert (by simpa using hβγ), Finset.sum_singleton, hcα, hβone, hγone] at h
    linarith
  rw [← R.compactCartanCorootEvaluation_sum_eq_sum_inversions h𝔱 hα.1 P,
    hsum, map_nsmul, two_nsmul] at hfour
  linarith

end Langlands.RealReductive.RealReductiveGroup
