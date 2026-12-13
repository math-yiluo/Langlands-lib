import Langlands.Representation.RealReductive.CompactCartanHighestWeightQuotient
import Langlands.Representation.RealReductive.CompactCartanCentralCharacter

/-! # Simple lowering relations for the full Lie algebra at a compact Cartan -/

noncomputable section

open LieAlgebra LieModule Langlands.Algebra.HarishChandra Langlands.Archimedean SpecialLinearWeights

set_option autoImplicit false

universe u v w

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)
  {𝔱 : LieSubalgebra ℝ R.lieAlgebra} {Δ : Set (𝔱 →ₗ[ℝ] ℂ)}
  {V : Type w} [AddCommGroup V] [Module ℂ V]

local notation "L" => R.complexLieAlgebra
local notation "H" => R.complexCartanSubalgebra 𝔱
local notation "W" => (𝔱 →ₗ[ℝ] ℂ)

open private root_ne_double_of_isRoot from
  Langlands.Representation.RealReductive.CompactCartanRhoPairing
open private rootSpace_eq_span_of_ne_zero from
  Langlands.Representation.RealReductive.CompactCartanKRootBasis

open private lie_eq_complexCartanForm from
  Langlands.Representation.RealReductive.CompactCartanInfinitesimalCharacter
open private exists_isSl2Triple_ellipticCartan from
  Langlands.Representation.RealReductive.EllipticCartanRootAlgebra

theorem mem_compactCartanWeightSpace_iff_complex
    {d : L →ₗ⁅ℂ⁆ Module.End ℂ V} {ν : W} {x : V} :
    x ∈ R.compactCartanWeightSpace d ν ↔
      ∀ Y : H, d Y x = R.complexCartanForm ν Y • x := by
  rw [R.mem_compactCartanWeightSpace]
  constructor
  · intro hx
    let f := (LinearMap.applyₗ (R := ℂ) x).comp (d.toLinearMap.comp (R.complexCartanSubalgebra 𝔱).incl.toLinearMap)
    let g := (LinearMap.toSpanSingleton ℂ V x).comp (R.complexCartanForm ν)
    have hfg : f = g := by
      apply R.complexCartan_ext
      intro X
      change d (R.complexCartanOne X) x = R.complexCartanForm ν (R.complexCartanOne X) • x
      rw [R.complexCartanForm_one]
      exact hx X
    exact fun Y => DFunLike.congr_fun hfg Y
  · intro hx X
    simpa only [R.complexCartanForm_one, R.coe_complexCartanOne] using hx (R.complexCartanOne X)

theorem mem_compactCartanHighestWeightSpace_complex
    {d : L →ₗ⁅ℂ⁆ Module.End ℂ V} {ν : W} {x : V} :
    x ∈ R.compactCartanHighestWeightSpace Δ d ν ↔
      (∀ Y : H, d Y x = R.complexCartanForm ν Y • x) ∧
      ∀ α ∈ Δ, ∀ Y ∈ R.rootSpace 𝔱 α, d Y x = 0 := by
  rw [R.mem_compactCartanHighestWeightSpace, R.mem_compactCartanWeightSpace_iff_complex]

theorem pow_mem_compactCartanWeightSpace (d : L →ₗ⁅ℂ⁆ Module.End ℂ V) {α ν : W}
    {Y : L} (hY : Y ∈ R.rootSpace 𝔱 α) {x : V} (hx : x ∈ R.compactCartanWeightSpace d ν)
    (n : ℕ) : (d Y ^ n) x ∈ R.compactCartanWeightSpace d (ν + n • α) := by
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, succ_nsmul, ← add_assoc]
    exact R.mem_compactCartanWeightSpace_root_apply ih hY

theorem isNilpotent_ad_of_mem_rootSpace (h𝔱 : R.IsCompactCartan 𝔱)
    {α : W} (hα : α ≠ 0) {Y : L} (hY : Y ∈ R.rootSpace 𝔱 α) :
    IsNilpotent (LieAlgebra.ad ℂ L Y) := by
  let χ (Z : H) := R.complexCartanForm α Z
  let : IsLieAbelian H := R.isLieAbelian_complexCartan h𝔱.1
  have hχ : χ ≠ 0 := by
    intro hz
    apply hα
    ext X
    simpa only [χ, R.complexCartanForm_one, Pi.zero_apply, LinearMap.zero_apply] using
      congrFun hz (R.complexCartanOne X)
  have hweight : Y ∈ LieModule.weightSpace L χ :=
    (LieModule.mem_weightSpace χ Y).mpr (lie_eq_complexCartanForm R hY)
  exact LieAlgebra.isNilpotent_ad_of_mem_rootSpace H hχ
    (LieModule.weightSpace_le_genWeightSpace L χ hweight)

private theorem lie_eq_zero_or_mem_positiveRoot_sub_of_simple (h𝔱 : R.IsCompactCartan 𝔱)
    (hΔ : R.IsPositiveSystem 𝔱 Δ) {α β : W}
    (hs : IsSimpleRoot Δ α) (hβ : β ∈ Δ) (hne : β ≠ α) {Y F : L}
    (hY : Y ∈ R.rootSpace 𝔱 β) (hF : F ∈ R.rootSpace 𝔱 (-α)) :
    ⁅Y, F⁆ = 0 ∨ (β - α) ∈ Δ ∧ ⁅Y, F⁆ ∈ R.rootSpace 𝔱 (β - α) := by
  by_cases hz : ⁅Y, F⁆ = 0
  · exact Or.inl hz
  right
  have hmem : ⁅Y, F⁆ ∈ R.rootSpace 𝔱 (β - α) := by
    change ⁅Y, F⁆ ∈ R.cartanRootSpace 𝔱 (β - α)
    simpa only [sub_eq_add_neg] using R.lie_mem_cartanRootSpace_add hY hF
  have hc : R.IsRoot 𝔱 (β - α) := ⟨sub_ne_zero.mpr hne, (Submodule.ne_bot_iff _).mpr ⟨_, hmem, hz⟩⟩
  refine ⟨?_, hmem⟩
  obtain ⟨X₀, hreg, rfl⟩ := hΔ
  refine ⟨hc, ?_⟩
  by_contra! h
  obtain ⟨him, hn⟩ := compactCartanRootNegation R 𝔱 h𝔱 _ hc
  have hne' : ((β - α) X₀).im ≠ 0 := fun hzero =>
    hreg (β - α) hc (Complex.ext (him X₀) hzero)
  exact hs.2 β hβ (-(β - α)) ⟨hn, by simpa using lt_of_le_of_ne h hne'⟩ (by abel)

/-- The first lowering power beyond the simple coroot weight is again a
highest-weight vector, with weight lowered by that power of the root. -/
theorem pow_succ_mem_compactCartanHighestWeightSpace_of_simple
    (h𝔱 : R.IsCompactCartan 𝔱) (hΔ : R.IsPositiveSystem 𝔱 Δ)
    {d : L →ₗ⁅ℂ⁆ Module.End ℂ V} {ν α : W} {x : V}
    (hx : x ∈ R.compactCartanHighestWeightSpace Δ d ν)
    (hν : ∀ X : 𝔱, (ν X).re = 0)
    (hs : IsSimpleRoot Δ α)
    {E F : L} (hE : (E : L) ∈ R.rootSpace 𝔱 α) (hF : (F : L) ∈ R.rootSpace 𝔱 (-α))
    (ht : IsSl2Triple (R.compactCartanCorootElement α : L) E F)
    {n : ℕ} (hn : R.compactCartanCorootEvaluation α ν = (n : ℝ)) :
    (d F ^ (n + 1)) x ∈
      R.compactCartanHighestWeightSpace Δ d (ν + (n + 1) • (-α)) := by
  obtain ⟨hweight, hkill⟩ := (R.mem_compactCartanHighestWeightSpace_complex).mp hx
  have hw := (R.mem_compactCartanWeightSpace_iff_complex).mpr hweight
  refine (R.mem_compactCartanHighestWeightSpace_complex).mpr
    ⟨(R.mem_compactCartanWeightSpace_iff_complex).mp
      (R.pow_mem_compactCartanWeightSpace d hF hw (n + 1)), ?_⟩
  have hroot := (IsPositiveSystem.isRoot R 𝔱 hΔ hs.1)
  have hkillE : d E ((d F ^ (n + 1)) x) = 0 := by
    by_cases hx₀ : x = 0
    · simp [hx₀]
    let : LieRingModule (Module.End ℂ V) V := LieRingModule.ofAssociativeModule
    let : LieModule ℂ (Module.End ℂ V) V := LieModule.ofAssociativeModule
    let : LieRingModule L V := LieRingModule.compLieHom V d
    let : LieModule ℂ L V := LieModule.compLieHom V d
    have hp : ht.HasPrimitiveVectorWith x (n : ℂ) := by
      refine ⟨hx₀, ?_, hkill α hs.1 E hE⟩
      change d (R.compactCartanCorootElement α) x = _
      rw [hweight, R.compactCartanForm_corootElement h𝔱 hroot hν, hn, Complex.ofReal_natCast]
    have he := hp.lie_e_pow_succ_toEnd_f n
    change d E ((d F ^ (n + 1)) x) = _ at he
    simpa only [sub_self, mul_zero, zero_smul] using he
  have hother (m : ℕ) : ∀ β ∈ Δ, β ≠ α →
      ∀ Y : L, (Y : L) ∈ R.rootSpace 𝔱 β → d Y ((d F ^ m) x) = 0 := by
    induction m with
    | zero => simpa using fun β hβ _ Y hY => hkill β hβ Y hY
    | succ m ih =>
      intro β hβ hne Y hY
      have h := LinearMap.congr_fun (map_lie_eq d Y F) ((d F ^ m) x)
      simp only [LinearMap.sub_apply, Module.End.mul_apply, ih β hβ hne Y hY,
        map_zero, sub_zero] at h
      rw [pow_succ', Module.End.mul_apply, h]
      rcases lie_eq_zero_or_mem_positiveRoot_sub_of_simple R h𝔱 hΔ hs hβ hne hY hF
        with hzero | ⟨hpos, hrootspace⟩
      · simp [hzero]
      · have hne' : β - α ≠ α := fun he =>
          root_ne_double_of_isRoot R h𝔱 hroot (IsPositiveSystem.isRoot R 𝔱 hΔ hβ) (calc
            β = β - α + α := (sub_add_cancel β α).symm
            _ = (2 : ℝ) • α := by rw [he, two_smul])
        exact ih (β - α) hpos hne' _ hrootspace
  intro β hβ Y hY
  by_cases he : β = α
  · subst β
    rw [rootSpace_eq_span_of_ne_zero R h𝔱 hroot.1 hE
      (ht.e_ne_zero)] at hY
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hY
    have hYE : c • E = Y := hc
    rw [← hYE, map_smul, LinearMap.smul_apply, hkillE, smul_zero]
  · exact hother (n + 1) β hβ he Y hY

/-- The sum of the enveloping orbits of the simple lowering relations. -/
def compactCartanFullLoweringSubmodule (Δ : Set W)
    (d : L →ₗ⁅ℂ⁆ Module.End ℂ V) (x : V)
    (n : {α // IsSimpleRoot Δ α} → ℕ)
    (F : {α // IsSimpleRoot Δ α} → L) : Submodule ℂ V :=
  ⨆ α, cyclicLieSubmodule d ((d (F α) ^ (n α + 1)) x)

private theorem pow_fullQuotientLieAction_mk {d : L →ₗ⁅ℂ⁆ Module.End ℂ V}
    (S : Submodule ℂ V) (hS : ∀ Y, S ≤ S.comap (d Y)) (Y : L) (m : ℕ) (x : V) :
    (quotientLieAction d S hS Y ^ m) (S.mkQ x) = S.mkQ ((d Y ^ m) x) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ih]
    rfl

set_option maxHeartbeats 800000 in
/-- A dominant analytically integral weight has a cyclic highest-weight
module on which both operators of each simple root triple are locally nilpotent. -/
theorem exists_integrable_fullHighestWeightModule [ConnectedSpace G]
    (h𝔱 : R.IsCompactCartan 𝔱) (hΔ : R.IsPositiveSystem 𝔱 Δ)
    {ν : W} (hν : R.IsDominant 𝔱 Δ ν ∧ R.IsAnalyticallyIntegral 𝔱 ν) :
    ∃ (M : Type u) (_ : AddCommGroup M) (_ : Module ℂ M)
      (d : L →ₗ⁅ℂ⁆ Module.End ℂ M) (x : M), x ≠ 0 ∧
      x ∈ R.compactCartanHighestWeightSpace Δ d ν ∧
      cyclicLieSubmodule d x = ⊤ ∧
      ∀ α, IsSimpleRoot Δ α →
        ∃ (E F : L), (E : L) ∈ R.rootSpace 𝔱 α ∧ (F : L) ∈ R.rootSpace 𝔱 (-α) ∧
          IsSl2Triple (R.compactCartanCorootElement α : L) E F ∧
          ∀ y : M, (∃ i : ℕ, (d E ^ i) y = 0) ∧ ∃ j : ℕ, (d F ^ j) y = 0 := by
  classical
  have hI := R.isInnerType_of_connectedSpace
  obtain ⟨X₀, hreg, hΔeq⟩ := hΔ
  let X := -Complex.I • R.complexCartanOne X₀
  obtain ⟨B, β, hbForm, hbRoot, _⟩ := R.exists_sortedWeightBasis h𝔱 X₀ hreg
  have hbPos := R.sortedWeightBasis_realWeight_pos_iff hΔeq B hbForm hbRoot
  have hΔ : R.IsPositiveSystem 𝔱 Δ := ⟨X₀, hreg, hΔeq⟩
  obtain ⟨M, _, _, π, w, _, hw₀, hkill, hweight, _⟩ :=
    B.exists_highestWeightModule (R.isLieAbelian_complexCartan h𝔱.1) (R.complexCartanForm ν)
  let C := cyclicLieSubmodule π w
  let d := HarishChandraPair.restrictLieAction π C fun Y _ => cyclicLieSubmodule_stable π w Y
  let x : C := ⟨w, mem_cyclicLieSubmodule π w⟩
  have hx₀ : x ≠ 0 := fun h => hw₀ (congrArg Subtype.val h)
  have hcyc : cyclicLieSubmodule d x = ⊤ := by
    apply top_unique
    intro y _
    obtain ⟨a, ha⟩ := y.property
    exact ⟨a, Subtype.ext ((lift_apply_map_of_intertwines d π C.subtype
      (fun _ _ => rfl) a x).trans ha)⟩
  have hx : x ∈ R.compactCartanHighestWeightSpace Δ d ν := by
    apply (R.mem_compactCartanHighestWeightSpace_complex).mpr
    constructor
    · exact fun Z => Subtype.ext (hweight Z)
    · intro γ hγ Y hY
      apply Subtype.ext
      change π Y w = 0
      apply hkill Y
      let ψ : H → ℂ := fun Z => R.complexCartanForm γ Z
      have hpos : 0 < (ψ X).re := by
        change 0 < (R.complexCartanForm γ (-Complex.I • R.complexCartanOne X₀)).re
        rw [R.complexCartanForm_grade_re]
        exact (hΔeq ▸ hγ).2
      apply le_iSup₂ (f := fun χ (_ : 0 < (χ X).re) =>
        (LieModule.weightSpace L χ : Submodule ℂ L)) ψ hpos
      exact (LieModule.mem_weightSpace ψ Y).mpr (lie_eq_complexCartanForm R hY)
  let I := {α : W // IsSimpleRoot Δ α}
  have hnat (α : I) : ∃ n : ℕ, R.compactCartanCorootEvaluation α.1 ν = (n : ℝ) := by
    have hroot := IsPositiveSystem.isRoot R 𝔱 hΔ α.2.1
    obtain ⟨m, hm⟩ := R.exists_int_compactCartanCorootEvaluation_of_isAnalyticallyIntegral
      hI h𝔱 hroot hν.2
    have hnonneg : 0 ≤ R.compactCartanCorootEvaluation α.1 ν := by
      rw [R.compactCartanCorootEvaluation_apply]
      exact mul_nonneg
        (div_nonneg (by norm_num) (R.rootPairing_self_pos_of_isEllipticCartan hI
          h𝔱.isEllipticCartan hroot).le) (hν.1 α.1 α.2.1)
    have hm₀ : 0 ≤ m := by exact_mod_cast (hm ▸ hnonneg)
    exact ⟨m.toNat, hm.trans (by exact_mod_cast (Int.toNat_of_nonneg hm₀).symm)⟩
  choose n hn using hnat
  have htriple (α : I) : ∃ E F : L, E ∈ R.rootSpace 𝔱 α.1 ∧ F ∈ R.rootSpace 𝔱 (-α.1) ∧
      IsSl2Triple (R.compactCartanCorootElement α.1 : L) E F := by
    obtain ⟨E, hE, F, hF, ht⟩ := exists_isSl2Triple_ellipticCartan R hI h𝔱.isEllipticCartan
      (IsPositiveSystem.isRoot R 𝔱 hΔ α.2.1)
    exact ⟨E, F, hE, hF, ht⟩
  choose E F hE hF ht using htriple
  let z (α : I) := (d (F α) ^ (n α + 1)) x
  let S := R.compactCartanFullLoweringSubmodule Δ d x n F
  have hstab (Y : L) : S ≤ S.comap (d Y) := by
    change (⨆ α, cyclicLieSubmodule d (z α)) ≤ S.comap (d Y)
    exact iSup_le fun α _ hy =>
      Submodule.mem_iSup_of_mem α (cyclicLieSubmodule_stable d (z α) Y hy)
  let Q : L →ₗ⁅ℂ⁆ Module.End ℂ (C ⧸ S) := quotientLieAction d S hstab
  let xQ := S.mkQ x
  let b := B.b.reindex Fin.revPerm
  let grade (i : Fin B.n) := realWeight B.w X i.rev
  have hb (i : Fin B.n) : b i = B.b i.rev := by
    change (B.b.reindex Fin.revPerm) i = _
    rw [Module.Basis.reindex_apply, Fin.revPerm_symm]
    rfl
  have hmono : Monotone grade := fun _ _ hij => B.antitone (Fin.rev_le_rev.mpr hij)
  have hbracket (i : Fin B.n) : ⁅(X : L), b i⁆ = (grade i : ℂ) • b i := by
    rw [hb, B.lie_eq]
    congr 1
    change B.w i.rev X = ((B.w i.rev X).re : ℂ)
    have hre : (β i.rev X₀).re = 0 := by
      by_cases h : β i.rev = 0
      · simp [h]
      · exact (compactCartanRootNegation R 𝔱 h𝔱 _ ⟨h,
          (Submodule.ne_bot_iff _).mpr ⟨_, hbRoot i.rev,
            B.b.ne_zero i.rev⟩⟩).1 X₀
    rw [hbForm, R.complexCartanForm_grade_re]
    exact R.complexCartanForm_grade_eq_of_imaginary _ _ hre
  have hline {μ : W} {y : C} (hy : y ∈ R.compactCartanHighestWeightSpace Δ d μ)
      (i : Fin B.n) (hi : 0 ≤ grade i) : d (b i) y ∈ ℂ ∙ y := by
    obtain ⟨hwy, hky⟩ := (R.mem_compactCartanHighestWeightSpace_complex).mp hy
    rcases hi.eq_or_lt with hg | hg
    · let Y : H := ⟨B.b i.rev, (B.zero _ hg.symm).1⟩
      have hY' : (Y : L) = b i := (hb i).symm
      rw [← hY', hwy]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self y)
    · rw [hb, hky (β i.rev) ((hbPos i.rev).mp hg) _ (hbRoot i.rev)]
      exact Submodule.zero_mem _
  have hbelow (α : I) :
      cyclicLieSubmodule d (z α) ≤
        ⨆ c ∈ {c : ℂ | c.re < (R.complexCartanForm ν X).re}, (d X).eigenspace c := by
    let μ := ν + (n α + 1) • (-α.1)
    let c := R.complexCartanForm μ X
    have hz : z α ∈ R.compactCartanHighestWeightSpace Δ d μ :=
      R.pow_succ_mem_compactCartanHighestWeightSpace_of_simple h𝔱 ⟨X₀, hreg, hΔeq⟩ hx
        (R.re_eq_zero_of_isAnalyticallyIntegral h𝔱 hν.2) α.2 (hE α) (hF α) (ht α) (hn α)
    have hzX : d X (z α) = c • z α :=
      ((R.mem_compactCartanHighestWeightSpace_complex).mp hz).1 X
    have hαpos : 0 < (α.1 X₀).im :=
      (Eq.mp (congrArg (α.1 ∈ · : Set W → Prop) hΔeq) α.2.1).2
    have hc : c.re < (R.complexCartanForm ν X).re := by
      change (R.complexCartanForm μ X).re < _
      rw [R.complexCartanForm_grade_re, R.complexCartanForm_grade_re]
      let p : W →ₗ[ℝ] ℝ := Complex.imLm ∘ₗ LinearMap.applyₗ X₀
      change p μ < p ν
      simp only [μ, map_add, map_nsmul, map_neg, nsmul_eq_mul]
      change (ν X₀).im + ((n α + 1 : ℕ) : ℝ) * (-(α.1 X₀).im) < (ν X₀).im
      linarith [mul_pos (show (0 : ℝ) < ((n α + 1 : ℕ) : ℝ) by positivity) hαpos]
    refine (cyclicLieSubmodule_le_highestLine_sup d (z α) X c hzX b grade hmono
      hbracket (hline hz)).trans (sup_le ?_ ?_)
    · exact (Submodule.span_singleton_le_iff_mem _ _).mpr
        (Submodule.mem_iSup_of_mem c
          (Submodule.mem_iSup_of_mem hc (Module.End.mem_eigenspace_iff.mpr hzX)))
    · exact iSup₂_le fun a ha => le_iSup_of_le a (le_iSup_of_le (ha.trans hc) le_rfl)
  have hxQ₀ : xQ ≠ 0 := by
    intro hxQ
    have hmem : x ∈ S := (Submodule.Quotient.mk_eq_zero S).mp hxQ
    have hS : S ≤ ⨆ c ∈ {c : ℂ | c.re < (R.complexCartanForm ν X).re},
        (d X).eigenspace c := iSup_le hbelow
    have heig : x ∈ (d X).eigenspace (R.complexCartanForm ν X) :=
      Module.End.mem_eigenspace_iff.mpr (((R.mem_compactCartanHighestWeightSpace_complex).mp hx).1 X)
    have hdisj := (Module.End.eigenspaces_iSupIndep (d X)).disjoint_biSup
      (y := {c : ℂ | c.re < (R.complexCartanForm ν X).re})
      (x := R.complexCartanForm ν X) (by simp)
    exact hx₀ ((Submodule.disjoint_def.mp hdisj) x heig (hS hmem))
  have hxQhigh : xQ ∈ R.compactCartanHighestWeightSpace Δ Q ν := by
    obtain ⟨hw, hk⟩ := (R.mem_compactCartanHighestWeightSpace_complex).mp hx
    apply (R.mem_compactCartanHighestWeightSpace_complex).mpr
    refine ⟨fun Y => ?_, fun α ha Y hY => ?_⟩
    · change S.mkQ (d Y x) = _
      rw [hw, map_smul]
    · change S.mkQ (d Y x) = 0
      rw [hk α ha Y hY, map_zero]
  have hQcyc : cyclicLieSubmodule Q xQ = ⊤ := by
    apply top_unique
    intro y _
    obtain ⟨y, rfl⟩ := S.mkQ_surjective y
    obtain ⟨a, ha⟩ : y ∈ cyclicLieSubmodule d x := hcyc ▸ Submodule.mem_top
    refine ⟨a, ?_⟩
    change UniversalEnvelopingAlgebra.lift ℂ Q a (S.mkQ x) = S.mkQ y
    rw [← lift_apply_map_of_intertwines d Q S.mkQ (fun _ _ => rfl),
      show UniversalEnvelopingAlgebra.lift ℂ d a x = y from ha]
  refine ⟨C ⧸ S, inferInstance, inferInstance, Q, xQ, hxQ₀, hxQhigh, hQcyc, ?_⟩
  intro α hs
  let a : I := ⟨α, hs⟩
  refine ⟨E a, F a, hE a, hF a, ht a, fun y => ⟨?_, ?_⟩⟩
  · apply (mem_locallyNilpotentSubmodule _ _).mp
    apply cyclicLieSubmodule_le_locallyNilpotentSubmodule Q (E a)
      (R.isNilpotent_ad_of_mem_rootSpace h𝔱 (IsPositiveSystem.isRoot R 𝔱 hΔ hs.1).1 (hE a)) _
      (hQcyc ▸ Submodule.mem_top)
    refine ⟨1, ?_⟩
    rw [pow_one]
    exact ((R.mem_compactCartanHighestWeightSpace_complex).mp hxQhigh).2 α hs.1 (E a) (hE a)
  · apply (mem_locallyNilpotentSubmodule _ _).mp
    apply cyclicLieSubmodule_le_locallyNilpotentSubmodule Q (F a)
      (R.isNilpotent_ad_of_mem_rootSpace h𝔱 (neg_ne_zero.mpr (IsPositiveSystem.isRoot R 𝔱 hΔ hs.1).1) (hF a)) _
      (hQcyc ▸ Submodule.mem_top)
    refine ⟨n a + 1, ?_⟩
    rw [pow_fullQuotientLieAction_mk R S hstab]
    exact (Submodule.Quotient.mk_eq_zero S).mpr
      (Submodule.mem_iSup_of_mem a (mem_cyclicLieSubmodule d (z a)))

end Langlands.RealReductive.RealReductiveGroup
