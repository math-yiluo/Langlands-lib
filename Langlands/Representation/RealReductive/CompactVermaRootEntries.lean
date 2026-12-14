import Langlands.Representation.RealReductive.CompactCartanRootLifts
import Langlands.Representation.RealReductive.VermaNegativeLetterBasis
import Langlands.Representation.RealReductive.ZuckermanHomVanishing
import Langlands.Representation.RealReductive.ZuckermanVermaAdmissible

/-! # Compact root entries on the lowest Verma module -/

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

variable (D : R.CompactRootLifts ht Δ)
  (B : SortedWeightBasis (R.complexCartanSubalgebra 𝔱) (-Complex.I • R.complexCartanOne (-X₀)))
  (α : Fin B.n → 𝔱 →ₗ[ℝ] ℂ) (hw : ∀ i, B.w i = R.complexCartanForm (α i))
  (hb : ∀ i, B.b i ∈ R.cartanRootSpace 𝔱 (α i))
  (hc : ∀ β, R.IsRoot 𝔱 β → ∃ i, α i = β)

local notation "K" => B.NegativeLetterIndex
local notation "Z" => B.negativeLetterBasis hab ν

/-- The compact Cartan weight of an ordered monomial in the lowest Verma module. -/
def compactVermaWeight (m : K → ℕ) : t →ₗ[ℂ] ℂ :=
  R.compactWeightEquiv ht (lam + rho Δ) + ∑ k : K, m k • R.compactWeightEquiv ht (α k.val)

include hw in
theorem compactVermaWeight_apply (m : K → ℕ) (Y : t) :
    (d).comp R.kAlgebra.incl (Y : R.kAlgebra) ((Z) m) =
      R.compactVermaWeight (Δ := Δ) ht lam B α m Y • (Z) m := by
  obtain ⟨Y, rfl⟩ := (R.complexCartanInKEquiv ht).surjective Y
  change (d) (Y : L) ((Z) m) = R.compactVermaWeight (Δ := Δ) ht lam B α m (R.complexCartanInKEquiv ht Y) • (Z) m
  refine (B.negativeLetterBasis_weight hab ν m Y).trans ?_
  simp only [compactVermaWeight, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    hw, R.compactWeightEquiv_apply, nsmul_eq_mul]

include hb hc in
private theorem compact_lift_scalar (i : Fin D.n) :
    ∃ (j : Fin B.n) (c : ℂ), α j = D.β i ∧ c ≠ 0 ∧
      ((D.a i : R.kAlgebra) : L) = c • B.b j := by
  obtain ⟨j, hj⟩ := hc (D.β i) (D.compact i).1
  have hbj := hb j
  rw [hj] at hbj
  have hm := D.root i
  change ((D.a i : R.kAlgebra) : L) ∈ R.rootSpace 𝔱 (D.β i) at hm
  rw [rootSpace_eq_span_of_ne_zero R ht (D.compact i).1.1 hbj (B.b.ne_zero j)] at hm
  obtain ⟨c, he⟩ := Submodule.mem_span_singleton.mp hm
  refine ⟨j, c, hj, ?_, he.symm⟩
  intro h
  exact D.ne_zero R ht i (he.symm.trans (by rw [h, zero_smul]))

include hw hΔ in
private theorem compact_lift_letter_iff (i : Fin D.n) (j : Fin B.n) (hj : α j = D.β i) :
    realWeight B.w X j < 0 ↔ D.β i ∈ Δ := by
  have he : realWeight B.w X j = -(D.β i X₀).im := by
    simp [realWeight, hw, hj, map_smul, R.complexCartanForm_one, Complex.mul_re]
  rw [he, neg_lt_zero]
  subst Δ
  exact ⟨fun h => ⟨(D.compact i).1, h⟩, fun h => h.2⟩

include hw hb hc hΔ in
/-- Match each positive compact slot to one polynomial variable. Every entry
strictly increasing total degree is obtained by this matching. -/
theorem compactVermaWeight_entries {q : ℕ} (s : Fin q ↪ Fin D.n)
    (hs : ∀ i, i ∈ Set.range s ↔ D.β i ∈ Δ) :
    ∃ p : Fin q ↪ K,
      (∀ r m, R.compactVermaWeight (Δ := Δ) ht lam B α (m + Pi.single (p r) 1) =
        R.compactWeightEquiv ht (D.β (s r)) + R.compactVermaWeight (Δ := Δ) ht lam B α m) ∧
      ∀ i (u v : K → ℕ), (∑ k, u k) < ∑ k, v k →
        ((Z).coord v (d (D.a i) ((Z) u)) ≠ 0 ↔
          ∃ r, i = s r ∧ v = u + Pi.single (p r) 1) := by
  choose j c hj hn he using R.compact_lift_scalar ht D B α hb hc
  have hneg i := R.compact_lift_letter_iff ht hΔ D B α hw i (j i) (hj i)
  have hjinj : Function.Injective j := by
    intro i l h
    apply D.inj
    rw [← hj, ← hj, h]
  let p : Fin q ↪ K := ⟨fun r => ⟨j (s r), (hneg _).mpr ((hs _).mp ⟨r, rfl⟩)⟩,
    fun _ _ h => s.injective (hjinj (congrArg Subtype.val h))⟩
  refine ⟨p, ?_, ?_⟩
  · intro r m
    have heq : α (p r).val = D.β (s r) := hj _
    unfold compactVermaWeight
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, Pi.single_apply, ite_smul,
      one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, heq]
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


set_option maxHeartbeats 1000000 in
/-- Relative cohomology with a finite compact test module vanishes below the
number of positive compact roots, for every inducing parameter. -/
theorem lowestVerma_vanish_below [ConnectedSpace G] (E : ModuleRep.{v,u,u} R.compactPair)
    [FiniteDimensional ℂ E.Space] (i : ℕ) (hi : i < q) :
    Subsingleton (relativeLieAlgebraCohomology (homAction d E) t i) := by
  classical
  have hτ : R.IsKTypeDifferential E.groupAction E.lieAction :=
    ⟨E.isGKModule.2.1, E.isGKModule.2.2.1⟩
  obtain ⟨J, _, b, wt, hb⟩ := hτ.exists_cartan_weightBasis ht
  obtain ⟨D⟩ := R.nonempty_compactRootLifts ht hd
  obtain ⟨s, hs⟩ := D.positive_slots R ht hd
  have hneg : R.IsRegularElement 𝔱 (-X₀) :=
    fun γ hγ => by simpa only [map_neg, neg_ne_zero] using hX γ hγ
  obtain ⟨B, α, hw, hr, hc⟩ := R.exists_sortedWeightBasis ht (-X₀) hneg
  obtain ⟨p, hp, hl⟩ := R.compactVermaWeight_entries ht hΔ lam D B α hw hr hc s hs
  exact hom_vanish_below b ((d).comp R.kAlgebra.incl) E.lieAction t (fun j => e (wt j))
    (weightBasis_apply R ht E b wt hb) D.a D.b D.mkQ (fun j => e (D.β j)) D.weight
    (B.negativeLetterBasis (R.isLieAbelian_complexCartan ht.1) (R.complexCartanForm (lam + rho Δ)))
    (R.compactVermaWeight (Δ := Δ) ht lam B α)
    (R.compactVermaWeight_apply (Δ := Δ) ht lam B α hw) s p
    (verma_finite_weights R ht hX hΔ lam) hp hl i (by simpa using hi)

end Langlands.RealReductive.Zuckerman
