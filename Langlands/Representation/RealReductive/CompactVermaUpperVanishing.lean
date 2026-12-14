import Langlands.Representation.RealReductive.CompactVermaDualBasis
import Langlands.Representation.RealReductive.ZuckermanBlattnerSpectrum

/-! # Upper vanishing and the spectrum of middle Verma cohomology -/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

open Langlands.Algebra.HarishChandra Module
open private rootSpace_eq_span_of_ne_zero from
  Langlands.Representation.RealReductive.CompactCartanKRootBasis

universe u v

attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)
  {𝔱 : LieSubalgebra ℝ R.lieAlgebra} (ht : R.IsCompactCartan 𝔱)
  {X₀ : 𝔱} (hX : R.IsRegularElement 𝔱 X₀)
  {Δ : Set (𝔱 →ₗ[ℝ] ℂ)} (hΔ : Δ = R.positiveRootsOf 𝔱 X₀) (lam : 𝔱 →ₗ[ℝ] ℂ)

local notation "H" => R.complexCartanSubalgebra 𝔱
local notation "W" => 𝔱 →ₗ[ℝ] ℂ
local notation "L" => R.complexLieAlgebra
local notation "t" => R.complexCartanInK ht
local notation "d" => R.compactCartanLowestVermaAction Δ X₀ lam
local notation "X" => -Complex.I • R.complexCartanOne (-X₀)
local notation "ν" => R.complexCartanForm (lam + rho Δ)
local notation "hab" => R.isLieAbelian_complexCartan (And.left ht)

local notation "Ω" => (Neg.neg : (W) → (W)) '' Δ

variable (D : R.CompactRootLifts ht (Neg.neg '' Δ))
  (B : SortedWeightBasis (R.complexCartanSubalgebra 𝔱) (-Complex.I • R.complexCartanOne (-X₀)))
  (α : Fin B.n → 𝔱 →ₗ[ℝ] ℂ) (hw : ∀ i, B.w i = R.complexCartanForm (α i))
  (hb : ∀ i, B.b i ∈ R.cartanRootSpace 𝔱 (α i))
  (hc : ∀ β, R.IsRoot 𝔱 β → ∃ i, α i = β)

local notation "K" => B.NegativeLetterIndex
local notation "Z" => B.negativeLetterBasis hab ν
local notation "wt" => R.compactVermaWeight (Δ := Δ) ht lam B α

/-- Conjugate lifts of compact quotient roots for the opposite positive system. -/
def CompactRootLifts.conjugateLift (i : Fin D.n) : L := R.complexLieConj (D.a i)

include hb hc in
private theorem conjugateLift_scalar (i : Fin D.n) :
    ∃ (j : Fin B.n) (c : ℂ), α j = -D.β i ∧ c ≠ 0 ∧
      D.conjugateLift R ht i = c • B.b j := by
  have hr := compactCartanRootNegation R 𝔱 ht (D.β i) (D.compact i).1
  obtain ⟨j, hj⟩ := hc _ hr.2
  have hbj := hb j
  rw [hj] at hbj
  have hm : D.conjugateLift R ht i ∈ R.rootSpace 𝔱 (-D.β i) :=
    complexLieConj_mem_cartanRootSpace_neg hr.1 (D.root i)
  rw [rootSpace_eq_span_of_ne_zero R ht hr.2.1 hbj (B.b.ne_zero j)] at hm
  obtain ⟨c, he⟩ := Submodule.mem_span_singleton.mp hm
  refine ⟨j, c, hj, ?_, he.symm⟩
  intro h
  rw [h, zero_smul, CompactRootLifts.conjugateLift] at he
  have he' := congrArg R.complexLieConj he
  rw [map_zero, complexLieConj_complexLieConj] at he'
  exact D.ne_zero R ht i he'.symm

include hw hΔ in
private theorem conjugateLift_letter_iff (i : Fin D.n) (j : Fin B.n) (hj : α j = -D.β i) :
    realWeight B.w X j < 0 ↔ D.β i ∈ Ω := by
  have he : realWeight B.w X j = -((-D.β i) X₀).im := by
    simp [realWeight, hw, hj, map_smul, R.complexCartanForm_one, Complex.mul_re]
  rw [he, neg_lt_zero]
  subst Δ
  constructor
  · intro h
    exact ⟨-D.β i, ⟨(compactCartanRootNegation R 𝔱 ht _ (D.compact i).1).2, h⟩, neg_neg _⟩
  · rintro ⟨a, ha, heq⟩
    rw [← heq, neg_neg]
    exact ha.2

include hw hb hc hΔ in
theorem conjugateLift_entries {q : ℕ} (s : Fin q ↪ Fin D.n)
    (hs : ∀ i, i ∈ Set.range s ↔ D.β i ∈ Ω) :
    ∃ p : Fin q ↪ K,
      (∀ r m, wt m = R.compactWeightEquiv ht (D.β (s r)) + wt (m + Pi.single (p r) 1)) ∧
      ∀ i (u v : K → ℕ), (∑ k, u k) < ∑ k, v k →
        ((Z).coord v (d (D.conjugateLift R ht i) ((Z) u)) ≠ 0 ↔
          ∃ r, i = s r ∧ v = u + Pi.single (p r) 1) := by
  choose j c hj hn he using R.conjugateLift_scalar ht D B α hb hc
  have hneg i := R.conjugateLift_letter_iff ht hΔ D B α hw i (j i) (hj i)
  have hjinj : Function.Injective j := by
    intro i l h
    apply D.inj
    apply neg_injective
    rw [← hj, ← hj, h]
  let p : Fin q ↪ K := ⟨fun r => ⟨j (s r), (hneg _).mpr ((hs _).mp ⟨r, rfl⟩)⟩,
    fun _ _ h => s.injective (hjinj (congrArg Subtype.val h))⟩
  refine ⟨p, ?_, ?_⟩
  · intro r m
    have heq : α (p r).val = -D.β (s r) := hj _
    unfold compactVermaWeight
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, Pi.single_apply, ite_smul,
      one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, heq, map_neg]
    abel
  · intro i u v huv
    rw [he, map_smul, LinearMap.smul_apply, map_smul, smul_eq_mul, ne_eq, mul_eq_zero,
      not_or, and_iff_right (hn i)]
    refine (B.negativeLetterBasis_action hab ν u v (j i) huv).trans ?_
    constructor
    · rintro ⟨k, hk, hv⟩
      have hi := (hs i).mpr ((hneg i).mp (hk ▸ k.property))
      obtain ⟨r, rfl⟩ := hi
      exact ⟨r, rfl, (show k = p r from Subtype.ext hk) ▸ hv⟩
    · rintro ⟨r, rfl, hv⟩
      exact ⟨p r, rfl, hv⟩

end Langlands.RealReductive.RealReductiveGroup

namespace Langlands.RealReductive.Zuckerman

open Langlands.Archimedean HarishChandraPair RealReductiveGroup Module
open private verma_finite_weights weightBasis_apply from
  Langlands.Representation.RealReductive.ZuckermanVermaAdmissible

universe u v

attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)
  {𝔱 : LieSubalgebra ℝ R.lieAlgebra} (ht : R.IsCompactCartan 𝔱)
  {X₀ : 𝔱} (hX : R.IsRegularElement 𝔱 X₀)
  {Δ : Set (𝔱 →ₗ[ℝ] ℂ)} (hΔ : Δ = R.positiveRootsOf 𝔱 X₀) (lam : 𝔱 →ₗ[ℝ] ℂ)

local notation "t" => R.complexCartanInK ht
local notation "d" => R.compactCartanLowestVermaAction Δ X₀ lam
local notation "hd" => (Exists.intro X₀ (And.intro hX hΔ) : R.IsPositiveSystem 𝔱 Δ)
local notation "q" => Finset.card (R.compactPositiveRootsFinset ht hd)
local notation "e" => R.compactWeightEquiv ht

private theorem opposite_compact_card (hp : R.IsPositiveSystem 𝔱 Δ) :
    (R.compactPositiveRootsFinset ht (R.isPositiveSystem_neg_image ht hp)).card =
      (R.compactPositiveRootsFinset ht hp).card := by
  classical
  have h : R.compactPositiveRootsFinset ht (R.isPositiveSystem_neg_image ht hp) =
      (R.compactPositiveRootsFinset ht hp).image Neg.neg := by
    ext a
    rw [R.mem_compactPositiveRootsFinset, R.compactPositiveRoots_neg_image ht, Finset.mem_image]
    simp only [Set.mem_image, R.mem_compactPositiveRootsFinset]
  rw [h, Finset.card_image_of_injective _ neg_injective]

set_option maxHeartbeats 1200000 in
theorem lowestVerma_vanish_above [ConnectedSpace G] (him : ∀ Y, (lam Y).re = 0)
    (hdom : R.IsDominant 𝔱 Δ lam) (E : ModuleRep.{v,u,u} R.compactPair)
    [FiniteDimensional ℂ E.Space] (i : ℕ) (hi : q < i) :
    Subsingleton (relativeLieAlgebraCohomology (homAction d E) t i) := by
  classical
  have hτ : R.IsKTypeDifferential E.groupAction E.lieAction :=
    ⟨E.isGKModule.2.1, E.isGKModule.2.2.1⟩
  obtain ⟨J, _, b, wt, hb⟩ := hτ.exists_cartan_weightBasis ht
  have hop := R.isPositiveSystem_neg_image ht hd
  obtain ⟨D⟩ := R.nonempty_compactRootLifts ht hop
  obtain ⟨s, hs⟩ := D.positive_slots R ht hop
  have hneg : R.IsRegularElement 𝔱 (-X₀) :=
    fun a ha => by simpa only [map_neg, neg_ne_zero] using hX a ha
  obtain ⟨B, α, hw, hr, hc⟩ := R.exists_sortedWeightBasis ht (-X₀) hneg
  obtain ⟨p, hp, hl⟩ := R.conjugateLift_entries ht hΔ lam D B α hw hr hc s hs
  obtain ⟨c, hcw, htr⟩ := R.exists_compactVermaDual ht hX hΔ lam B α hw hr hc him hdom
  refine hom_vanish_above b ((d).comp R.kAlgebra.incl) E.lieAction t (fun j => e (wt j))
    (weightBasis_apply R ht E b wt hb) D.a D.b D.mkQ (fun j => e (D.β j)) D.weight
    c (R.compactVermaWeight (Δ := Δ) ht lam B α) hcw s p
    (verma_finite_weights R ht hX hΔ lam) hp ?_ i ?_
  · intro j u v huv
    exact (htr (D.a j) u v).trans (hl j u v huv)
  · rw [Fintype.card_fin, Fintype.card_fin]
    exact lt_of_le_of_lt (D.card_le R ht hop)
      (Nat.add_lt_add_right (by rw [opposite_compact_card R ht hd]; exact hi) _)

/-- The middle Verma construction has the Blattner spectrum for the chamber
of the parameter when the shifted parameter is analytically integral. -/
theorem middleVermaModule_blattner [ConnectedSpace G] (hp : R.positiveRootsOfForm 𝔱 lam = Δ)
    (hint : R.IsAnalyticallyIntegral 𝔱 (lam - rho Δ)) :
    R.HasBlattnerSpectrum 𝔱 lam (middleVermaModule R ht hX hΔ lam).lieAction := by
  have him := R.re_eq_zero_of_isAnalyticallyIntegral_sub_rho ht hd hint
  have hdom : R.IsDominant 𝔱 Δ lam := by
    intro a ha
    rw [← hp] at ha
    exact ha.2.le
  apply middleVermaModule_spectrum R ht hX hΔ lam hp
  intro E _ _ i hi
  rcases hi.lt_or_gt with h | h
  · exact lowestVerma_vanish_below R ht hX hΔ lam E i h
  · exact lowestVerma_vanish_above R ht hX hΔ lam him hdom E i h

end Langlands.RealReductive.Zuckerman
