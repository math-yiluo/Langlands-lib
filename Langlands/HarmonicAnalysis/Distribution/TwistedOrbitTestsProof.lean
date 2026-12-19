import Langlands.HarmonicAnalysis.Distribution.TwistedOrbitTests
import Langlands.HarmonicAnalysis.Distribution.HomogeneousPositivityProof
import Langlands.Topology.CompactOpen.NeighborhoodBasis
import Mathlib.Topology.Algebra.Group.OpenMapping

/-!
# One test per orbit for distributions transforming by a character

A transitive space carries a single test detecting every distribution that
transforms by a locally constant character, and a closed invariant subset
with finitely many orbits carries one such test per orbit.
-/

noncomputable section

namespace Langlands.HarmonicAnalysis.Distribution

open Set MulAction FiniteOrbitVanishingProof Hecke.TestFunction
open scoped _root_.Topology

universe u v

namespace TwistedOrbitTestsProof

/-- A distribution vanishing on the indicator of every compact clopen set is
zero: a test function is a finite combination of the indicators of its
nonzero level sets. -/
theorem eq_zero_of_characteristic_eq_zero {X : Type*} [TopologicalSpace X]
    (D : Distribution X) (hD : ∀ (U : Set X) (hU : IsClopen U) (hc : IsCompact U),
      D (characteristic hU hc) = 0) : D = 0 := by
  classical
  ext f
  let S : Set ℂ := {c | c ∈ Set.range f ∧ c ≠ 0}
  have hS : S.Finite :=
    (finite_range_of_locallyConstant_of_hasCompactSupport
      f.locallyConstant f.hasCompactSupport).subset (fun _ hc => hc.1)
  let : Fintype S := hS.fintype
  let φ (c : S) := characteristic (f.locallyConstant.isClopen_fiber c.val)
    (isCompact_fiber f c.property.2)
  have hsum : f = ∑ c : S, c.val • φ c := by
    ext x
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul]
    by_cases hx : f x = 0
    · simp [φ, characteristic_apply, hx, fun c : S => c.property.2.symm]
    · let c : S := ⟨f x, ⟨⟨x, rfl⟩, hx⟩⟩
      rw [Finset.sum_eq_single c]
      · simp [φ, c, characteristic_apply]
      · intro b _ hb
        have hne : f x ≠ b.val := fun h => hb (Subtype.ext h.symm)
        simp [φ, characteristic_apply, hne]
      · simp
  have hφ (c : S) : D (φ c) = 0 := hD _ _ _
  rw [hsum, map_sum]
  simp [hφ]

/-- A subgroup of a nonarchimedean group is nonarchimedean in the subspace
topology: intersect an open subgroup of the ambient group with it. -/
theorem nonarchimedeanGroup_subgroup {G : Type*} [Group G] [TopologicalSpace G]
    [NonarchimedeanGroup G] (H : Subgroup G) : NonarchimedeanGroup H where
  is_nonarchimedean U hU := by
    obtain ⟨t, ht, htU⟩ := (mem_nhds_induced Subtype.val (1 : H) U).mp hU
    obtain ⟨V, hV⟩ := NonarchimedeanGroup.is_nonarchimedean t ht
    exact ⟨V.comap H.subtype continuous_subtype_val, fun k hk => htU (hV hk)⟩

section Translation

variable {G : Type u} [Group G] {X : Type v} [TopologicalSpace X] [T2Space X]
  [MulAction G X] [ContinuousConstSMul G X]

/-- Translation of a vanishing open restriction: if a distribution transforming
by `ω` kills every test supported in the open set `O`, it kills every test
supported in `g⁻¹ O`. -/
theorem restrictOpen_preimage_eq_zero (ω : G →* ℂˣ) (D : Distribution X)
    (hD : ∀ g : G, pushforward (Homeomorph.smul g) D = (ω g : ℂ) • D)
    {O : Set X} (hO : IsOpen O)
    (hDO : ∀ f : SchwartzBruhat X, (∀ x, x ∉ O → f x = 0) → D f = 0) (g : G) :
    restrictOpen (hO.preimage (continuous_const_smul g)) D = 0 := by
  have hW : IsOpen ((fun x : X => g • x) ⁻¹' O) := hO.preimage (continuous_const_smul g)
  ext φ
  let ψ : SchwartzBruhat X := SchwartzBruhat.extendZero hW φ
  let χ : SchwartzBruhat X := pullback (Homeomorph.smul g⁻¹) ψ
  have hψ : ψ = pullback (Homeomorph.smul g) χ := by
    ext x
    simp [χ, smul_smul]
  have hχ : ∀ x, x ∉ O → χ x = 0 := by
    intro x hx
    change ψ (g⁻¹ • x) = 0
    apply SchwartzBruhat.extendZero_apply_of_not_mem hW φ
    change ¬ (g • g⁻¹ • x ∈ O)
    rwa [smul_inv_smul]
  change D ψ = 0
  rw [hψ]
  change pushforward (Homeomorph.smul g) D χ = 0
  rw [hD g, LinearMap.smul_apply, hDO χ hχ, smul_zero]

end Translation

section Transitive

variable {G : Type u} [Group G] [TopologicalSpace G] [NonarchimedeanGroup G]
  [LocallyCompactSpace G] [SigmaCompactSpace G]
  {X : Type v} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [TotallyDisconnectedSpace X] [MulAction G X] [ContinuousSMul G X]

/-- On a transitive space, the indicator of the orbit of a compact open
subgroup of `ker ω` detects every distribution transforming by `ω`. -/
theorem transitive_test [IsPretransitive G X] (ω : G →* ℂˣ) (hω : IsLocallyConstant ω) :
    ∃ f : SchwartzBruhat X, ∀ D : Distribution X,
      (∀ g : G, pushforward (Homeomorph.smul g) D = (ω g : ℂ) • D) → D f = 0 → D = 0 := by
  classical
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x₀⟩⟩
  · refine ⟨0, fun D _ _ => ?_⟩
    ext f
    have : f = 0 := by
      ext x
      exact (IsEmpty.false x).elim
    simp [this]
  have : BaireSpace X := BaireSpace.of_t2Space_locallyCompactSpace
  have hker : (ω : G → ℂˣ) ⁻¹' {1} ∈ 𝓝 (1 : G) :=
    (hω.isOpen_fiber 1).mem_nhds (by simp)
  obtain ⟨K, hKc, hKω⟩ := Langlands.compactOpenSubgroupBasis G _ hker
  let H : Subgroup G := K.toSubgroup
  let O : Set X := orbit H x₀
  have hOimage : O = (fun g : G => g • x₀) '' (K : Set G) := by
    ext x
    constructor
    · rintro ⟨h, rfl⟩
      exact ⟨h.val, h.property, rfl⟩
    · rintro ⟨g, hg, rfl⟩
      exact ⟨⟨g, hg⟩, rfl⟩
  have hOopen : IsOpen O := by
    rw [hOimage]
    exact isOpenMap_smul_of_sigmaCompact (G := G) x₀ _ K.isOpen
  have hOcompact : IsCompact O := by
    rw [hOimage]
    exact hKc.image (continuous_id.smul continuous_const)
  have hOclopen : IsClopen O := ⟨hOcompact.isClosed, hOopen⟩
  refine ⟨characteristic hOclopen hOcompact, fun D hD hDf => ?_⟩
  -- the group `H` and the space `O`
  have : NonarchimedeanGroup H := nonarchimedeanGroup_subgroup H
  have : LocallyCompactSpace H := K.isOpen.locallyCompactSpace
  have : CompactSpace H := isCompact_iff_compactSpace.mp hKc
  have : LocallyCompactSpace O := hOopen.locallyCompactSpace
  have : CompactSpace O := isCompact_iff_compactSpace.mp hOcompact
  have : ContinuousSMul H O :=
    Topology.IsInducing.subtypeVal.continuousSMul continuous_subtype_val rfl
  let e : SchwartzBruhat O →ₗ[ℂ] SchwartzBruhat X := SchwartzBruhat.extendZero hOopen
  have he (φ : SchwartzBruhat O) (a : O) : e φ a.val = φ a :=
    SchwartzBruhat.extendZero_apply_subtype hOopen φ a
  have hoff (φ : SchwartzBruhat O) (x : X) (hx : x ∉ O) : e φ x = 0 :=
    SchwartzBruhat.extendZero_apply_of_not_mem hOopen φ hx
  let F : Distribution O := D.comp e
  -- `F` is invariant under `H`, which lies in the kernel of `ω`
  have hFinv : ∀ h : H, pushforward (Homeomorph.smul h) F = F := by
    intro h
    have hg : ∀ a ∈ O, Homeomorph.smul (h : G) a ∈ O ∧
        (Homeomorph.smul (h : G)).symm a ∈ O :=
      fun a ha => ⟨mem_orbit_of_mem_orbit h ha, mem_orbit_of_mem_orbit h⁻¹ ha⟩
    have heq : restrictHomeomorph (Homeomorph.smul (h : G)) O hg =
        (Homeomorph.smul h : O ≃ₜ O) := by
      ext a
      rfl
    have hωh : ((ω h : ℂˣ) : ℂ) = 1 := by
      have := hKω h.property
      simp only [mem_preimage, mem_singleton_iff] at this
      rw [this, Units.val_one]
    have hpush := extension_dual_pushforward e he hoff D (Homeomorph.smul (h : G)) hg
      (ω h : ℂ) (hD h)
    rwa [heq, hωh, one_smul] at hpush
  -- `F` vanishes on the indicator of the whole compact space `O`
  have huniv : e (characteristic isClopen_univ isCompact_univ) =
      characteristic hOclopen hOcompact := by
    ext x
    by_cases hx : x ∈ O
    · rw [show x = (⟨x, hx⟩ : O).val from rfl, he]
      simp [characteristic_apply, hx]
    · rw [hoff _ x hx]
      simp [characteristic_apply, hx]
  have hFuniv : F (characteristic isClopen_univ isCompact_univ) = 0 := by
    change D (e _) = 0
    rw [huniv]
    exact hDf
  have hFzero : F = 0 := by
    apply eq_zero_of_characteristic_eq_zero F
    intro V hV hcV
    by_cases hVne : V.Nonempty
    · obtain ⟨q, -, hq⟩ := homogeneousIndicatorProportionality H O F hFinv V univ
        hV hcV isClopen_univ isCompact_univ hVne
        ⟨⟨x₀, mem_orbit_self x₀⟩, mem_univ _⟩
      rw [hq, hFuniv, mul_zero]
    · have : characteristic hV hcV = 0 := by
        ext a
        simp [characteristic_apply, show a ∉ V from fun ha => hVne ⟨a, ha⟩]
      rw [this, map_zero]
  -- hence `D` kills every test supported in `O`, and by translation in any `g⁻¹ O`
  have hDO : ∀ f : SchwartzBruhat X, (∀ x, x ∉ O → f x = 0) → D f = 0 := by
    intro f hf
    obtain ⟨φ, hφ⟩ := exists_extension_eq e he hoff f hf
    rw [← hφ]
    exact congrArg (fun W : Distribution O => W φ) hFzero
  have hsupp : D ∈ supportedOn (∅ : Set X) := by
    apply openRestrictionLocality X ∅ D
    intro x _
    obtain ⟨g, hg⟩ := exists_smul_eq G x x₀
    refine ⟨_, hOopen.preimage (continuous_const_smul g), ?_,
      restrictOpen_preimage_eq_zero ω D hD hOopen hDO g⟩
    change g • x ∈ O
    rw [hg]
    exact mem_orbit_self x₀
  ext f
  exact hsupp f (fun _ h => h.elim)

end Transitive

section FiniteOrbits

variable {G : Type u} [Group G] [TopologicalSpace G] [NonarchimedeanGroup G]
  [LocallyCompactSpace G] [SigmaCompactSpace G]
  {X : Type v} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [TotallyDisconnectedSpace X] [MulAction G X] [ContinuousSMul G X]

/-- A relatively open orbit `G y` of a closed invariant set `C` carries one test
such that a distribution supported on `C`, transforming by `ω` and vanishing on
the test, is supported on `C \ G y`. -/
theorem exists_orbit_test (ω : G →* ℂˣ) (hω : IsLocallyConstant ω)
    {C : Set X} (hC : IsClosed C) (hinv : ∀ (g : G) (x : X), x ∈ C → g • x ∈ C)
    {y : X} (hy : y ∈ C) {V : Set X} (hV : IsOpen V) (horbit : V ∩ C = orbit G y) :
    ∃ f₀ : SchwartzBruhat X, ∀ D ∈ supportedOn C,
      (∀ g : G, pushforward (Homeomorph.smul g) D = (ω g : ℂ) • D) → D f₀ = 0 →
        D ∈ supportedOn (C \ orbit G y) := by
  let Y : SubMulAction G X := ⟨C, fun g _ hx => hinv g _ hx⟩
  let yY : Y := ⟨y, hy⟩
  let O : Set Y := orbit G yY
  have hOV : O = Subtype.val ⁻¹' V := by
    ext a
    change a ∈ orbit G yY ↔ a.val ∈ V
    rw [SubMulAction.mem_orbit_subMul_iff, ← horbit]
    exact ⟨And.left, fun h => ⟨h, a.property⟩⟩
  have hO : IsOpen O := hOV ▸ hV.preimage continuous_subtype_val
  have : LocallyCompactSpace Y := hC.locallyCompactSpace
  have : LocallyCompactSpace O := hO.locallyCompactSpace
  have : ContinuousSMul G O :=
    Topology.IsInducing.subtypeVal.continuousSMul continuous_id rfl
  obtain ⟨φ, hφ⟩ := transitive_test (G := G) (X := O) ω hω
  let r : SchwartzBruhat X →ₗ[ℂ] SchwartzBruhat C := SchwartzBruhat.restrictClosed hC
  have hr (f : SchwartzBruhat X) (a : C) : r f a = f a.val :=
    SchwartzBruhat.restrictClosed_apply hC f a
  have hsurj : Function.Surjective r := SchwartzBruhat.closedRestrictionSurjective X C hC
  let e : SchwartzBruhat O →ₗ[ℂ] SchwartzBruhat Y := SchwartzBruhat.extendZero hO
  have he (f : SchwartzBruhat O) (a : O) : e f a.val = f a :=
    SchwartzBruhat.extendZero_apply_subtype hO f a
  have hoff (f : SchwartzBruhat O) (a : Y) (ha : a ∉ O) : e f a = 0 :=
    SchwartzBruhat.extendZero_apply_of_not_mem hO f ha
  obtain ⟨f₀, hf₀⟩ := hsurj (e φ)
  refine ⟨f₀, fun D hD hDeq hDf₀ => ?_⟩
  obtain ⟨E, hE⟩ := exists_descent r hr hsurj D hD
  have hFeq : ∀ g : G, pushforward (Homeomorph.smul g : O ≃ₜ O) (E.comp e) =
      (ω g : ℂ) • E.comp e := by
    intro g
    have hYg (x : X) (hx : x ∈ C) :
        Homeomorph.smul g x ∈ C ∧ (Homeomorph.smul g).symm x ∈ C :=
      ⟨hinv g x hx, hinv g⁻¹ x hx⟩
    have hEY : pushforward (Homeomorph.smul g : Y ≃ₜ Y) E = (ω g : ℂ) • E := by
      have heq : restrictHomeomorph (Homeomorph.smul g) C hYg =
          (Homeomorph.smul g : Y ≃ₜ Y) := by
        ext a
        rfl
      have h := descent_pushforward r hr hsurj D E hE (Homeomorph.smul g) hYg (ω g)
        (hDeq g)
      rwa [heq] at h
    have hOg (a : Y) (ha : a ∈ O) :
        Homeomorph.smul g a ∈ O ∧ (Homeomorph.smul g).symm a ∈ O :=
      ⟨mem_orbit_of_mem_orbit g ha, mem_orbit_of_mem_orbit g⁻¹ ha⟩
    have heq : restrictHomeomorph (Homeomorph.smul g) O hOg =
        (Homeomorph.smul g : O ≃ₜ O) := by
      ext a
      rfl
    have h := extension_dual_pushforward e he hoff E (Homeomorph.smul g) hOg (ω g) hEY
    rwa [heq] at h
  have hF0 : E.comp e φ = 0 := by
    change E (e φ) = 0
    rw [← hf₀, hE]
    exact hDf₀
  have hF : E.comp e = 0 := hφ _ hFeq hF0
  intro f hf
  obtain ⟨ψ, hψ⟩ := exists_extension_eq e he hoff (r f) fun a ha => by
    rw [hr]
    exact hf a.val ⟨a.property, fun ha' => ha (SubMulAction.mem_orbit_subMul_iff.mpr ha')⟩
  rw [← hE, ← hψ]
  exact congrArg (fun W : Distribution O => W ψ) hF

/-- Strong induction on the number of orbits in a closed invariant set,
removing one relatively open orbit and one test at each step. -/
theorem finite_orbit_tests (ω : G →* ℂˣ) (hω : IsLocallyConstant ω)
    {Z : Set X} (hZ : IsClosed Z) (hinv : ∀ (g : G) (x : X), x ∈ Z → g • x ∈ Z)
    (hfin : (Quotient.mk (orbitRel G X) '' Z).Finite) :
    ∃ s : Finset (SchwartzBruhat X), s.card ≤ (Quotient.mk (orbitRel G X) '' Z).ncard ∧
      ∀ D ∈ supportedOn Z, (∀ g : G, pushforward (Homeomorph.smul g) D = (ω g : ℂ) • D) →
        (∀ f ∈ s, D f = 0) → D = 0 := by
  classical
  suffices ∀ (n : ℕ) (C : Set X), IsClosed C →
      (∀ (g : G) (x : X), x ∈ C → g • x ∈ C) →
      (Quotient.mk (orbitRel G X) '' C).Finite →
      (Quotient.mk (orbitRel G X) '' C).ncard = n →
      ∃ s : Finset (SchwartzBruhat X), s.card ≤ n ∧
        ∀ D ∈ supportedOn C,
          (∀ g : G, pushforward (Homeomorph.smul g) D = (ω g : ℂ) • D) →
          (∀ f ∈ s, D f = 0) → D = 0 from
    this _ Z hZ hinv hfin rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro C hC hCinv hCfin hn
    rcases C.eq_empty_or_nonempty with rfl | hne
    · refine ⟨∅, by simp, fun D hD _ _ => ?_⟩
      ext f
      exact hD f (by simp)
    obtain ⟨y, hy, V, hV, hVO⟩ := exists_relOpen_orbit_of_finite_image hC hCinv hCfin hne
    obtain ⟨hclosed, hinv', hlt⟩ := remove_relOpen_orbit hC hCinv hCfin hy hV hVO
    obtain ⟨f₀, hf₀⟩ := exists_orbit_test ω hω hC hCinv hy hV hVO
    obtain ⟨s, hs, hsD⟩ := ih _ (hn ▸ hlt) (C \ orbit G y) hclosed hinv'
      (hCfin.subset (image_mono sdiff_subset)) rfl
    refine ⟨insert f₀ s, ?_, fun D hD hDeq hDs => ?_⟩
    · calc (insert f₀ s).card ≤ s.card + 1 := Finset.card_insert_le f₀ s
        _ ≤ (Quotient.mk (orbitRel G X) '' (C \ orbit G y)).ncard + 1 := by omega
        _ ≤ n := by omega
    · exact hsD D (hf₀ D hD hDeq (hDs f₀ (Finset.mem_insert_self f₀ s))) hDeq
        (fun f hf => hDs f (Finset.mem_insert_of_mem hf))

end FiniteOrbits

end TwistedOrbitTestsProof

open TwistedOrbitTestsProof in
/-- A single test detects the distributions transforming by a locally constant
character on a transitive space. -/
theorem transitiveCharacterTest : TransitiveCharacterTestStatement.{u, v} := by
  intro G _ _ _ _ _ X _ _ _ _ _ _ _ ω hω
  exact transitive_test ω hω

open TwistedOrbitTestsProof in
/-- At most one test per orbit detects the distributions transforming by a
locally constant character and supported on a closed invariant set with finitely
many orbits. -/
theorem finiteOrbitCharacterTests : FiniteOrbitCharacterTestsStatement.{u, v} := by
  intro G _ _ _ _ _ X _ _ _ _ _ _ ω hω Z hZ hinv hfin
  exact finite_orbit_tests ω hω hZ hinv hfin

/-- Both detection statements, at the universes of the statement. -/
theorem twistedOrbitTests : TwistedOrbitTestsStatement.{u, v} :=
  ⟨transitiveCharacterTest, finiteOrbitCharacterTests⟩

end Langlands.HarmonicAnalysis.Distribution
