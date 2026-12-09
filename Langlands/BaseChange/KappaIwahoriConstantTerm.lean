import Langlands.BaseChange.IwahoriSliceTrace
import Langlands.BaseChange.KappaParabolicConstantTerm
import Langlands.BaseChange.NormalizedParabolicConstantTermUnit
import Langlands.BaseChange.RotationCosetConstantTerm

/-! # Weighted parabolic constant terms of Iwahori tests -/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange

open BushnellKutzko.SplitTypeJacquet GeneralLinear Geometric HarmonicAnalysis
  IwahoriSliceTrace MeasureTheory ParabolicConstantTerm ParabolicCosetIndex
  ParahoricCosetConstantTerm TwistedVanDijk ValuativeRel

universe u

variable (F : Type u) [Field F] [ValuativeRel F] {n : ℕ} (B : BlockShape (n + 1))

local notation "G" => GeneralLinear (n + 1) F
local notation "M" => B.Levi F
local notation "I" => J0 F (blkOf (BlockShape.singletons (n + 1)))
local notation "K" => standardMaximalCompact F (n + 1)

/-- The standard Iwahori in a standard Levi is the inverse image of the ambient Iwahori. -/
def standardLeviIwahori : Subgroup M :=
  (I).comap (B.leviEmbedding F)

private theorem Kint_eq_standardMaximalCompact : Kint F n = K := by
  ext g
  rw [mem_Kint_iff, standardMaximalCompact, Langlands.GeneralLinearGroup.mem_integralSubgroup]
  simp only [Valuation.mem_integer_iff]

private theorem permutation_conj_mem_of_mem_standardLeviIwahori
    (w : MinimalRepresentatives B (BlockShape.singletons (n + 1)))
    {l : M} (hl : l ∈ standardLeviIwahori F B) :
    permutation (n + 1) F w.val * B.leviEmbedding F l * (permutation (n + 1) F w.val)⁻¹ ∈ I := by
  let r := permutation (n + 1) F w.val
  have hentry (m : M) (hm : InOrd (blkOf (BlockShape.singletons (n + 1)))
      (B.leviEmbedding F m).val) :
      InOrd (blkOf (BlockShape.singletons (n + 1))) (r * B.leviEmbedding F m * r⁻¹).val := by
    rw [inOrd_singletons_iff] at hm ⊢
    constructor
    · intro a b
      rw [permutation_conjugate_entry]
      exact hm.1 _ _
    · intro a b hab
      rw [permutation_conjugate_entry]
      obtain ⟨⟨i, s⟩, hs⟩ := B.indexEquiv.surjective (w.val⁻¹ a)
      obtain ⟨⟨j, t⟩, ht⟩ := B.indexEquiv.surjective (w.val⁻¹ b)
      change B.index i s = w.val⁻¹ a at hs
      change B.index j t = w.val⁻¹ b at ht
      rw [← hs, ← ht]
      by_cases hij : i = j
      · subst j
        have hst : w.val (B.index i t) < w.val (B.index i s) := by
          rw [ht, hs]
          simpa using hab
        exact hm.2 _ _ (index_strictMono B i ((w.property.1 i).lt_iff_lt.mp hst))
      · rw [B.leviEmbedding_apply_ne F m s t hij, map_zero]
        exact zero_lt_one
  have hl' : l⁻¹ ∈ standardLeviIwahori F B := (standardLeviIwahori F B).inv_mem hl
  refine ⟨hentry l hl.1, ?_⟩
  have h := hentry l⁻¹ hl'.1
  convert h using 2
  simp only [map_inv, mul_inv_rev, inv_inv, mul_assoc]
  rfl

variable [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace (B.unipotentRadical F)] [BorelSpace (B.unipotentRadical F)]

private theorem radicalConstantTerm_mul_left (ψ : SchwartzBruhat G)
    {l : M} (hl : B.leviEmbedding F l ∈ K) (hψ : ∀ g, ψ (B.leviEmbedding F l * g) = ψ g)
    (m : M) : radicalConstantTerm F B ψ (l * m) = radicalConstantTerm F B ψ m := by
  have hcomp : l ∈ (leviIntegralCompacts F B : Set M) := by
    rw [coe_leviIntegralCompacts]
    exact (leviEmbedding_mem_integralGL_iff B l).mp hl
  rw [radicalConstantTerm_apply, radicalConstantTerm_apply, map_mul,
    leviHalfModulus_eq_one_of_mem_leviIntegralCompacts F B l hcomp, one_mul, map_mul]
  congr 1
  exact integral_congr_ae (Filter.Eventually.of_forall fun u => by
    change ψ (B.leviEmbedding F l * B.leviEmbedding F m * ((u : B.parabolic F) : G)) =
      ψ (B.leviEmbedding F m * ((u : B.parabolic F) : G))
    rw [mul_assoc, hψ])

variable [MeasurableSpace (standardMaximalCompact F (n + 1))]
  [BorelSpace (standardMaximalCompact F (n + 1))]
  (κ : Fˣ →* Circle) (hκ : Continuous κ)

/-- For a determinant character trivial on the maximal compact, a Levi distribution
invariant under integral conjugation and vanishing on left Iwahori invariant tests
annihilates weighted constant terms of bi-Iwahori invariant tests. -/
def KappaIwahoriConstantTermVanishingStatement : Prop :=
  (∀ k ∈ K, κ (determinant k) = 1) →
  ∀ (f : SchwartzBruhat G), f ∈ Hecke.TestFunction.biInvariant I I →
    ∀ D : Distribution M,
      (∀ l : M, B.leviEmbedding F l ∈ K →
        ∀ ψ, D (Hecke.TestFunction.pullback (Distribution.conjugationHomeomorph l) ψ) = D ψ) →
      (∀ ψ : SchwartzBruhat M,
        (∀ l ∈ standardLeviIwahori F B, ∀ m, ψ (l * m) = ψ m) → D ψ = 0) →
      D (kappaParabolicConstantTerm F B κ hκ f) = 0

set_option maxHeartbeats 850000 in
theorem kappaIwahoriConstantTermVanishing : KappaIwahoriConstantTermVanishingStatement F B κ hκ := by
  classical
  intro hκK f hf D hD hzero
  have hterms : kappaParabolicConstantTerm F B κ hκ f = normalizedParabolicConstantTerm F B f := by
    apply schwartzBruhat_ext
    intro m
    rw [kappaParabolicConstantTerm_apply, normalizedParabolicConstantTerm_apply]
    congr 1
    apply integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    apply integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
    rw [hκK k.val k.property, Circle.coe_one, one_mul]
  have hIK : I ≤ K := by
    rw [← Kint_eq_standardMaximalCompact F]
    exact J0_le_Kint _
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[F]
  have hI : IsOpen (I : Set G) := SubfieldOrbitalDescent.isOpen_J0 hϖ _
  have := finite_quotient F I hI
  let := Fintype.ofFinite (K ⧸ (I).subgroupOf K)
  let W := MinimalRepresentatives B (BlockShape.singletons (n + 1))
  let r (w : W) := (permutation (n + 1) F w.val)⁻¹
  have hrK (w : W) : r w ∈ K := by
    change (permutation (n + 1) F w.val)⁻¹ ∈ K
    rw [← Kint_eq_standardMaximalCompact F, ← RotationCosetConstantTerm.lift_permutation_inv w.val]
    exact (IntegralReduction.lift 𝒪[F] n (permutation (n + 1) 𝓀[F] w.val)⁻¹).property
  have hcover (k : K) :
      ∃ (w : W) (l : M) (v : B.unipotentRadical F), ∃ j ∈ I,
        B.leviEmbedding F l ∈ K ∧ ((v : B.parabolic F) : G) ∈ K ∧
        k.val = B.leviEmbedding F l * ((v : B.parabolic F) : G) * r w * j := by
    obtain ⟨w, hw⟩ := (parabolicParahoricRepresentative_bijective F n B _).2
      (DoubleCoset.mk (B.parabolic F) I k.val)
    obtain ⟨p, hp, j, hj, he⟩ := DoubleCoset.eq.mp hw
    rw [RotationCosetConstantTerm.lift_permutation_inv w.val] at he
    change k.val = p * r w * j at he
    have hpK : p ∈ K := by
      have h : p = k.val * j⁻¹ * (r w)⁻¹ := by rw [he]; group
      rw [h]
      exact mul_mem (mul_mem k.property (inv_mem (hIK hj))) (inv_mem (hrK w))
    let p' : B.parabolic F := ⟨p, hp⟩
    let l := B.leviProjection F p'
    have hlK : B.leviEmbedding F l ∈ K :=
      leviPart_mem_of_closed B (blockDiagonalClosed_standardMaximalCompact F B) p' hpK
    let v : B.unipotentRadical F :=
      ⟨(B.leviInParabolic F l)⁻¹ * p', by
        change B.leviProjection F ((B.leviInParabolic F l)⁻¹ * p') = 1
        rw [map_mul, map_inv, B.leviProjection_section, inv_mul_cancel]⟩
    refine ⟨w, l, v, j, hj, hlK, ?_, ?_⟩
    · change (B.leviEmbedding F l)⁻¹ * p ∈ K
      exact mul_mem (inv_mem hlK) hpK
    · change k.val = B.leviEmbedding F l * ((B.leviEmbedding F l)⁻¹ * p) * r w * j
      rwa [mul_inv_cancel_left]
  choose w hw using fun q : K ⧸ (I).subgroupOf K => hcover (Quotient.out q)
  have hfConj (j : G) (hj : j ∈ I) (x : G) : f (j⁻¹ * x * j) = f x := by
    rw [hf.2 ⟨j, hj⟩, hf.1 ⟨j⁻¹, inv_mem hj⟩]
  rw [hterms, distribution_normalizedParabolicConstantTerm_eq_sum F B I hI f hfConj D hD
    (fun q => r (w q)) hw]
  have hvanish (q : K ⧸ (I).subgroupOf K) :
      D (radicalConstantTerm F B (conj F (r (w q)) f)) = 0 := by
    apply hzero
    intro l hl m
    refine radicalConstantTerm_mul_left F B _ (hIK hl) (fun x => ?_) m
    have hmem : (r (w q))⁻¹ * B.leviEmbedding F l * r (w q) ∈ I := by
      simpa only [r, inv_inv] using permutation_conj_mem_of_mem_standardLeviIwahori F B (w q) hl
    rw [conj_apply, conj_apply, show (r (w q))⁻¹ * (B.leviEmbedding F l * x) * r (w q) =
      ((r (w q))⁻¹ * B.leviEmbedding F l * r (w q)) * ((r (w q))⁻¹ * x * r (w q)) by group]
    exact hf.1 ⟨_, hmem⟩ _
  simp only [hvanish, Finset.sum_const_zero, mul_zero]

end Langlands.BaseChange
