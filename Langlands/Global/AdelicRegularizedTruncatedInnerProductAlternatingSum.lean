import Langlands.Global.AdelicRegularizedTruncatedInnerProductAlternatingSumStatement
import Langlands.Global.AdelicRegularizedTruncatedInnerProductBasic
import Langlands.Global.AdelicTwistedPairingConvergence
import Langlands.Global.ArthurRelativeTruncationFull
import Langlands.Global.AdelicStandardTopAutomorphy
import Langlands.Global.AdelicCharacteristicRegionCovering
import Langlands.Global.ArthurNormOneTruncation
import Langlands.Global.ArthurTruncationCuspidal
import Langlands.LinearAlgebra.ArthurCombinatoricsSigma

/-! # The inner product of truncated forms as an alternating sum of regularized integrals: proof

Lapid 2011, Lemma 5 (1) (p.321). This module proves
`RegularizedTruncatedInnerProductAlternatingSumStatement` from the rapid decay of relative
truncations (`RelativeTruncationRapidDecayStatement`).

Lapid's argument: where the integrals converge, the left-hand side is
`∑_{Q ⊆ P} (−1)^{dim 𝔞_P^G} ∫_{Q(F) \ G(𝔸)¹} Λ^{T,Q}φ conj(Λ^{T,Q}ψ) e^{⟨ω, H_Q⟩}
  τ_Q^P(H − T) τ̂_P(H − T)`,
and for fixed `Q` the sum over `P ⊇ Q` of `(−1)^{dim 𝔞_P^G} τ_Q^P τ̂_P` vanishes unless `Q = G`
(Arthur 1978, the remark after Corollary 6.2). The term `Q = G` is the integral of
`Λ^T φ conj(Λ^T ψ)` over `G(F) \ G(𝔸)¹`, since `H_G = 0` on `G(𝔸)¹`.

* `ArthurRelative.sum_tau_mul_tauHat`: the vanishing identity for standard parabolic subgroups.
* `relativeTruncation_familyConstantTerm_of_rational`: `Λ^{T,Q}(φ_P) = Λ^{T,Q}φ` for `Q ⊆ P` and
  a continuous left `G(F)`-invariant `φ`.
* `sum_twistedPairingIntegrand_eq`: the alternating sum over `P ⊇ Q` of the integrands.
* `twistedPairingIntegrand_simpleFinset_of_normOne`: the integrand of the term `Q = P = G` on
  `G(𝔸)¹`.
* `sum_regularizedTruncatedInnerProduct_eq_integral`: the identity for forms whose relative
  truncations decay rapidly; on the common cone of convergence it is the computation above, and
  the continuation values at an arbitrary point are compared by
  `Langlands.Analysis.Meromorphic.hasContinuationValue_sum`.
* `regularizedTruncatedInnerProductAlternatingSum_of_rapidDecay`: the statement. -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false

/-! ### The vanishing identity for `τ_Q^P τ̂_P` -/

namespace Langlands.GroupScheme.ArthurRelative

open RealTorusSpace Finset

variable {F : Type} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G}
  [Mono i.hom.hom.left] {ν : cocharacterLattice T}
  (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
  (hν : IsGenericCocharacter i ν) (D : RelativeRootReflectionData i)

private theorem map_standardIndex_val (S : Finset (characterLattice T))
    (hS : (S : Set (characterLattice T)) ⊆ simpleRelativeRoots i ν) :
    (standardIndex hG hi ν (S : Set (characterLattice T))).map
      (Function.Embedding.subtype (· ∈ RelativeRoot.indivisibleRoots i)) = S := by
  classical
  ext α
  rw [mem_map]
  constructor
  · rintro ⟨β, hβ, rfl⟩
    exact ((mem_standardIndex hG hi ν).mp hβ).2
  · intro hα
    refine ⟨⟨α, simpleRelativeRoots_subset_indivisibleRoots hG hi ν (hS hα)⟩, ?_, rfl⟩
    exact (mem_standardIndex hG hi ν).mpr ⟨hS hα, hα⟩

include hν in
/-- **Arthur 1978, the remark after Corollary 6.2, for standard parabolic subgroups.** For
`Q ⊆ P` (`Δ_0^Q = SQ ⊆ SP = Δ_0^P`) and `H ∈ 𝔞_0`,
`∑_{Q ⊆ R ⊆ P} (−1)^{dim 𝔞_R^P} τ_Q^R(H) τ̂_R^P(H)` is `1` if `Q = P` and `0` otherwise. -/
theorem sum_tau_mul_tauHat {SQ SP : Finset (characterLattice T)}
    (hQP : SQ ⊆ SP) (hSP : (SP : Set (characterLattice T)) ⊆ simpleRelativeRoots i ν) (H : V T) :
    ∑ SR ∈ SP.powerset.filter (SQ ⊆ ·),
      (-1 : ℂ) ^ (SP.card - SR.card) *
        (tau hG hi ν D (SQ : Set (characterLattice T)) (SR : Set (characterLattice T)) H : ℂ) *
        (tauHat hG hi ν D (SR : Set (characterLattice T)) (SP : Set (characterLattice T)) H : ℂ) =
      if SQ = SP then 1 else 0 := by
  classical
  have := finite_indivisibleRoots hG hi
  let P := rootPairing hG hi D
  let b := base hG hi hν D
  let x := toCorootSpan hG hi D H
  let idx (S : Finset (characterLattice T)) := standardIndex hG hi ν (S : Set (characterLattice T))
  let valEmb := Function.Embedding.subtype (· ∈ RelativeRoot.indivisibleRoots i)
  have hmap {S : Finset (characterLattice T)} (hS : S ⊆ SP) : (idx S).map valEmb = S :=
    map_standardIndex_val hG hi S (fun _ ha => hSP (hS ha))
  have hidx {A B : Finset (characterLattice T)} (hAB : A ⊆ B) : idx A ⊆ idx B :=
    standardIndex_mono hG hi ν hAB
  have hcard {S : Finset (characterLattice T)} (hS : S ⊆ SP) : (idx S).card = S.card := by
    rw [← card_map (f := valEmb), hmap hS]
  have htop : idx SP ⊆ b.support := standardIndex_subset_support hG hi D hν _
  have hreindex : (∑ SR ∈ SP.powerset.filter (SQ ⊆ ·),
      (-1 : ℤ) ^ (SP.card - SR.card) * tau hG hi ν D (SQ : Set _) (SR : Set _) H *
        tauHat hG hi ν D (SR : Set _) (SP : Set _) H) =
      ∑ R ∈ (idx SP).powerset.filter (idx SQ ⊆ ·),
        (-1 : ℤ) ^ (idx SP \ R).card * ArthurCombinatorics.tau P (idx SQ) R x *
          ArthurCombinatorics.tauHat P R (idx SP) x := by
    apply sum_bij (fun SR _ => idx SR)
    · intro SR hSR
      rcases mem_filter.mp hSR with ⟨hSR, hQR⟩
      exact mem_filter.mpr ⟨mem_powerset.mpr (hidx (mem_powerset.mp hSR)), hidx hQR⟩
    · intro R hR R' hR' he
      have hm := congrArg (fun s => s.map valEmb) he
      rwa [hmap (mem_powerset.mp (mem_filter.mp hR).1),
        hmap (mem_powerset.mp (mem_filter.mp hR').1)] at hm
    · intro R hR
      obtain ⟨hRP, hQR⟩ := mem_filter.mp hR
      have hRP := mem_powerset.mp hRP
      let SR := R.map valEmb
      have hSR : SR ⊆ SP := by
        rw [← hmap le_rfl]
        exact map_subset_map.mpr hRP
      have hQSR : SQ ⊆ SR := by
        rw [← hmap hQP]
        exact map_subset_map.mpr hQR
      exact ⟨SR, mem_filter.mpr ⟨mem_powerset.mpr hSR, hQSR⟩,
        map_injective (f := valEmb) (hmap hSR)⟩
    · intro R hR
      obtain ⟨hRP, hQR⟩ := mem_filter.mp hR
      have hRP := mem_powerset.mp hRP
      rw [card_sdiff_of_subset (hidx hRP), hcard le_rfl, hcard hRP]
      rfl
  have hsum : (∑ R ∈ (idx SP).powerset.filter (idx SQ ⊆ ·),
        (-1 : ℤ) ^ (idx SP \ R).card * ArthurCombinatorics.tau P (idx SQ) R x *
          ArthurCombinatorics.tauHat P R (idx SP) x) = if SQ = SP then 1 else 0 := by
    by_cases he : SQ = SP
    · subst he
      rw [ite_eq_left rfl]
      have hfilter : (idx SQ).powerset.filter (idx SQ ⊆ ·) = {idx SQ} := by
        ext R
        simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton]
        constructor
        · intro h
          exact Finset.Subset.antisymm h.1 h.2
        · intro h
          rw [h]
          exact ⟨Finset.Subset.refl _, Finset.Subset.refl _⟩
      rw [hfilter, sum_singleton, Finset.sdiff_self, card_empty, pow_zero, one_mul,
        ArthurCombinatorics.tau_self, ArthurCombinatorics.tauHat_self, mul_one]
    · rw [ite_eq_right he]
      have hne : idx SQ ≠ idx SP := by
        intro hs
        have hm := congrArg (fun s => s.map valEmb) hs
        rw [hmap hQP, hmap le_rfl] at hm
        exact he hm
      have hs := ArthurCombinatorics.tauTauHat_sum_eq_sigma (P := P) (idx SQ) (idx SP) x
      rw [ArthurCombinatorics.sigma_self_eq_zero (b := b) (hidx hQP) htop hne x, mul_zero] at hs
      convert hs
  have hZ := hreindex.trans hsum
  exact_mod_cast hZ

end Langlands.GroupScheme.ArthurRelative

/-! ### The alternating sum -/

namespace Langlands.Global.ArthurTruncation

open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace AdelicGroupPoints
  Langlands.Automorphic.GroupSchemeFunctions ArthurParabolicSpaces PositiveRealTorus
  AdelicSiegelFactors Langlands.LinearAlgebra.RationalSpan Langlands.Analysis.Meromorphic

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffine G.X.left]
  [LocallyOfFiniteType G.X.hom] {T : CommGroupScheme (Spec (CommRingCat.of F))}
  {i : T.toGrp ⟶ G} [Mono i.hom.hom.left] {ν : cocharacterLattice T}
  (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
  (hν : IsGenericCocharacter i ν) (D : RelativeRootReflectionData i)
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact (Standard.parabolicHom i ν ∅) K)
  (hρ : Function.Bijective (restrictToTorus F i ν ∅))

local notation "Roots" => characterLattice T
local notation "Δ" => simpleRelativeRoots i ν
local notation "Points" => AdelicGroupPoints F G
local notation "𝓕" => StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν
set_option quotPrecheck false in
local notation "Q[" S "]" => (𝓕).finsetIndex S

/-- **`Λ^{T,Q}(φ_P) = Λ^{T,Q}φ` for a `G(F)`-invariant `φ`.** For standard parabolic subgroups
`Q ⊆ P` (`Δ_0^Q = SQ ⊆ SP = Δ_0^P`) and a continuous left `G(F)`-invariant function `φ`, the
relative truncation along `Q` of the constant term `φ_P` equals that of `φ`: both only involve
the constant terms along the standard parabolic subgroups `R ⊆ Q`, and `(φ_P)_R = φ_R`. -/
theorem relativeTruncation_familyConstantTerm_of_rational {SQ SP : Finset Roots}
    (hQP : SQ ⊆ SP) (hP : SP ⊆ simpleFinset ν hG hi) (Tp : V T) {φ : Points → ℂ}
    (hc : Continuous φ) (hinv : ∀ r ∈ rationalSubgroup F G, ∀ x, φ (r * x) = φ x) :
    relativeTruncation hG hi D hK hρ SQ Tp ((𝓕).constantTerm Q[SP] φ) =
      relativeTruncation hG hi D hK hρ SQ Tp φ := by
  have hle (A B : Finset Roots) (h : A ⊆ B) : Q[A] ≤ Q[B] := by
    change (A : Set Roots) ∩ Δ ⊆ (B : Set Roots) ∩ Δ
    exact Set.inter_subset_inter_left _ (Finset.coe_subset.mpr h)
  have hct : ∀ SR ∈ SQ.powerset, constantTerm F i ν (SR : Set Roots)
      ((𝓕).constantTerm Q[SP] φ) = constantTerm F i ν (SR : Set Roots) φ := by
    intro SR hSR
    have hRQ : SR ⊆ SQ := Finset.mem_powerset.mp hSR
    have hR : SR ⊆ simpleFinset ν hG hi := hRQ.trans (hQP.trans hP)
    rw [constantTerm_eq_standardFamily_constantTerm hG hi hν hR,
      constantTerm_eq_standardFamily_constantTerm hG hi hν hR]
    exact (𝓕).constantTerm_constantTerm_of_le_of_rationalParabolicInvariant
      (hle SR SP (hRQ.trans hQP)) hc
      (fun x hx g => hinv x (rationalImage_le_rationalSubgroup _ hx) g)
  funext x
  unfold relativeTruncation
  refine Finset.sum_congr rfl fun SR hSR => ?_
  rw [hct SR hSR]

/-- The integrand of the `Q`-term of `I_P(φ_P, ψ_P, τ̂_P, T, ω)` is that of `φ`, `ψ` themselves,
for continuous left `G(F)`-invariant `φ`, `ψ`. -/
theorem twistedPairingIntegrand_familyConstantTerm_of_rational {SQ SP : Finset Roots}
    (hQP : SQ ⊆ SP) (hP : SP ⊆ simpleFinset ν hG hi) (Tp : V T) (ω : V T →ₗ[ℝ] ℂ)
    {φ ψ : Points → ℂ} (hφc : Continuous φ)
    (hφinv : ∀ r ∈ rationalSubgroup F G, ∀ x, φ (r * x) = φ x) (hψc : Continuous ψ)
    (hψinv : ∀ r ∈ rationalSubgroup F G, ∀ x, ψ (r * x) = ψ x) :
    twistedPairingIntegrand hG hi D hK hρ SQ SP Tp ω ((𝓕).constantTerm Q[SP] φ)
        ((𝓕).constantTerm Q[SP] ψ) =
      twistedPairingIntegrand hG hi D hK hρ SQ SP Tp ω φ ψ := by
  funext x
  unfold twistedPairingIntegrand
  rw [relativeTruncation_familyConstantTerm_of_rational hG hi hν D hK hρ hQP hP Tp hφc hφinv,
    relativeTruncation_familyConstantTerm_of_rational hG hi hν D hK hρ hQP hP Tp hψc hψinv]

omit [IsAffine G.X.left] in
include hν in
/-- **The alternating sum over `P ⊇ Q` of the integrands.** For `Q` with `Δ_0^Q = SQ ⊆ Δ_0`,
`∑_{P ⊇ Q} (−1)^{dim 𝔞_P^G} Λ^{T,Q}φ conj(Λ^{T,Q}ψ) e^{⟨ω, H_Q⟩} τ_Q^P(H − T) τ̂_P(H − T)` is the
integrand for `Q = P = G` if `Q = G`, and `0` otherwise (`ArthurRelative.sum_tau_mul_tauHat`). -/
theorem sum_twistedPairingIntegrand_eq {SQ : Finset Roots} (hSQ : SQ ⊆ simpleFinset ν hG hi)
    (Tp : V T) (ω : V T →ₗ[ℝ] ℂ) (φ ψ : Points → ℂ) (x : Points) :
    ∑ SP ∈ (simpleFinset ν hG hi).powerset.filter (SQ ⊆ ·),
        (-1 : ℂ) ^ ((simpleFinset ν hG hi).card - SP.card) *
          twistedPairingIntegrand hG hi D hK hρ SQ SP Tp ω φ ψ x =
      if SQ = simpleFinset ν hG hi then twistedPairingIntegrand hG hi D hK hρ SQ SQ Tp ω φ ψ x
      else 0 := by
  have hroots : ((simpleFinset ν hG hi : Finset Roots) : Set Roots) = Δ := by
    ext α
    exact mem_simpleFinset hG hi
  have hsum := ArthurRelative.sum_tau_mul_tauHat hG hi hν D hSQ hroots.le
    (height hi hK hρ x - Tp)
  rw [hroots] at hsum
  have hfac : ∀ SP : Finset Roots, (-1 : ℂ) ^ ((simpleFinset ν hG hi).card - SP.card) *
      twistedPairingIntegrand hG hi D hK hρ SQ SP Tp ω φ ψ x =
      (relativeTruncation hG hi D hK hρ SQ Tp φ x *
        (starRingEnd ℂ) (relativeTruncation hG hi D hK hρ SQ Tp ψ x) *
        Complex.exp (ω (ArthurRelative.levelProjection hG hi ν D (SQ : Set Roots)
          (height hi hK hρ x)))) *
      ((-1 : ℂ) ^ ((simpleFinset ν hG hi).card - SP.card) *
        (ArthurRelative.tau hG hi ν D (SQ : Set Roots) (SP : Set Roots)
          (height hi hK hρ x - Tp) : ℂ) *
        (ArthurRelative.tauHat hG hi ν D (SP : Set Roots) Δ (height hi hK hρ x - Tp) : ℂ)) := by
    intro SP
    unfold twistedPairingIntegrand
    ring
  simp only [hfac]
  rw [← Finset.mul_sum, hsum]
  split_ifs with he
  · have hSQΔ : (SQ : Set Roots) = Δ := by rw [he, hroots]
    have h1 : ArthurRelative.tau hG hi ν D (SQ : Set Roots) (SQ : Set Roots)
        (height hi hK hρ x - Tp) = 1 := ArthurCombinatorics.tau_self _ _
    have h2 : ArthurRelative.tauHat hG hi ν D (SQ : Set Roots) Δ
        (height hi hK hρ x - Tp) = 1 := by
      rw [hSQΔ]
      exact ArthurCombinatorics.tauHat_self _ _
    unfold twistedPairingIntegrand
    rw [h1, h2]
    simp
  · rw [mul_zero]

omit [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] in
include hG hν in
/-- `H_G(x) = 0` for `x ∈ G(𝔸)¹`: the height of a norm-one point lies in `𝔞_0^G`, which the
projection to `𝔞_G` kills. -/
theorem levelProjection_simpleRelativeRoots_height_of_normOne {x : Points}
    (hx : x ∈ normOneSubgroup F G) :
    ArthurRelative.levelProjection hG hi ν D Δ (height hi hK hρ x) = 0 := by
  have hH := height_mem_realCorootSpan_of_normOne hG hi D hK hρ hx
  have h1 : ArthurRelative.levelProjection hG hi ν D Δ (height hi hK hρ x) ∈
      relativeCentralDirections i := by
    rw [← ArthurRelative.aSpace_simpleRelativeRoots hG hi hν]
    exact ArthurRelative.levelProjection_mem_rootAnnihilator hG hi D hν subset_rfl _
  have h2 : ArthurRelative.levelProjection hG hi ν D Δ (height hi hK hρ x) ∈
      D.realCorootSpan := by
    rw [ArthurRelative.levelProjection_eq]
    have h3 : (ArthurRelative.toCorootSpan hG hi D (height hi hK hρ x) : V T) =
        height hi hK hρ x :=
      congrArg Subtype.val (ArthurRelative.toCorootSpan_apply_coe hG hi D ⟨_, hH⟩)
    rw [h3, sub_self, zero_add]
    exact Submodule.coe_mem _
  exact (Submodule.disjoint_def.mp
    (ArthurRelative.isCompl_relativeCentralDirections hG hi D).disjoint) _ h1 h2

omit [IsAffine G.X.left] in
include hν in
/-- **The term `Q = P = G` on `G(𝔸)¹`.** For left `G(F)`-invariant `φ`, `ψ` and `x ∈ G(𝔸)¹`, the
integrand of the term `Q = P = G` is `Λ^T φ(x) conj(Λ^T ψ(x))`: `Λ^{T,G} = Λ^T`, `H_G(x) = 0`
and `τ_G^G = τ̂_G = 1`. -/
theorem twistedPairingIntegrand_simpleFinset_of_normOne (Tp : V T) (ω : V T →ₗ[ℝ] ℂ)
    {φ ψ : Points → ℂ} (hφinv : ∀ r ∈ rationalSubgroup F G, ∀ x, φ (r * x) = φ x)
    (hψinv : ∀ r ∈ rationalSubgroup F G, ∀ x, ψ (r * x) = ψ x) (x : normOneSubgroup F G) :
    twistedPairingIntegrand hG hi D hK hρ (simpleFinset ν hG hi) (simpleFinset ν hG hi) Tp ω φ ψ
        (x : Points) =
      normOneTruncation hG hi D hK hρ Tp (fun y => φ y) x *
        (starRingEnd ℂ) (normOneTruncation hG hi D hK hρ Tp (fun y => ψ y) x) := by
  have hroots : ((simpleFinset ν hG hi : Finset Roots) : Set Roots) = Δ := by
    ext α
    exact mem_simpleFinset hG hi
  have h1 : ArthurRelative.tau hG hi ν D Δ Δ (height hi hK hρ (x : Points) - Tp) = 1 :=
    ArthurCombinatorics.tau_self _ _
  have h2 : ArthurRelative.tauHat hG hi ν D Δ Δ (height hi hK hρ (x : Points) - Tp) = 1 :=
    ArthurCombinatorics.tauHat_self _ _
  unfold twistedPairingIntegrand
  rw [relativeTruncation_simpleFinset hG hi hν D hK hρ Tp φ hφinv,
    relativeTruncation_simpleFinset hG hi hν D hK hρ Tp ψ hψinv,
    normOneTruncation_restrict hG hi D hK hρ hν Tp φ x,
    normOneTruncation_restrict hG hi D hK hρ hν Tp ψ x, hroots,
    levelProjection_simpleRelativeRoots_height_of_normOne hG hi hν D hK hρ x.2, map_zero,
    Complex.exp_zero, h1, h2]
  simp

omit [IsAffine G.X.left] [Mono i.hom.hom.left] in
include hG hi hν in
/-- For the full set of simple roots, the subgroup `P(F)` of `G(𝔸)¹` is `G(F)`. -/
theorem parabolicNormOneSubgroup_simpleRelativeRoots :
    parabolicNormOneSubgroup i ν Δ = rationalNormOneSubgroup F G := by
  refine inf_eq_left.mpr fun x hx => ?_
  have hr : (x : Points) ∈ rationalSubgroup F G :=
    (InducedInnerProductIntegrable.mem_rationalNormOneSubgroup_iff x).mp hx
  refine Subgroup.mem_comap.mpr ⟨⟨(x : Points), hr⟩, ?_, rfl⟩
  have htop := parabolicRationalSubgroup_full_eq_top (F := F) hG hi hν
  rw [SetLike.mem_coe, htop]
  exact Subgroup.mem_top _

include hG hi hν in
/-- The integral over `P(F) \ G(𝔸)¹` for the full set of simple roots is the integral over
`G(F) \ G(𝔸)¹`. -/
theorem integral_parabolicNormOneQuotient_simpleFinset (μ₁ : Measure (normOneSubgroup F G))
    (f : normOneSubgroup F G → ℂ) :
    ∫ q, f q.out ∂(parabolicNormOneQuotientMeasure i ν
        ((simpleFinset ν hG hi : Finset Roots) : Set Roots) μ₁) =
      ∫ q : NormOneRationalQuotient F G, f q.out
        ∂(LeftCosetSpace.discreteQuotientMeasure (rationalNormOneSubgroup F G)
          (isDiscrete_rationalNormOneSubgroup F G) μ₁) := by
  have hroots : ((simpleFinset ν hG hi : Finset Roots) : Set Roots) = Δ := by
    ext α
    exact mem_simpleFinset hG hi
  have key : ∀ (Γ' : Subgroup (normOneSubgroup F G))
      (hd : IsDiscrete (Γ' : Set (normOneSubgroup F G))), Γ' = rationalNormOneSubgroup F G →
      ∫ q : LeftCosetSpace Γ', f q.out ∂(LeftCosetSpace.discreteQuotientMeasure Γ' hd μ₁) =
        ∫ q : NormOneRationalQuotient F G, f q.out
          ∂(LeftCosetSpace.discreteQuotientMeasure (rationalNormOneSubgroup F G)
            (isDiscrete_rationalNormOneSubgroup F G) μ₁) := by
    rintro Γ' hd rfl
    rfl
  unfold parabolicNormOneQuotientMeasure
  exact key _ _ (by rw [hroots]; exact parabolicNormOneSubgroup_simpleRelativeRoots hG hi hν)

include hν in
/-- **Lapid 2011, Lemma 5 (1), for forms whose relative truncations decay rapidly.** Let `φ`, `ψ`
be automorphic forms on `G(F) \ G(𝔸)` and `T` a truncation parameter such that for every
standard parabolic `Q` every automorphic form on `Q(F) U_Q(𝔸) \ G(𝔸)` has the rapid decay of
`relativeTruncation_positiveTorusMap_mul_decay_of_rapidDecay` (hypothesis `hLG`). If the
continuation of `I_P(φ_P, ψ_P, τ̂_P, T, ·)` has a value at `ω₀` for every standard parabolic `P`,
then `∑_P (−1)^{|Δ_0| − |Δ_0^P|} I_P(φ_P, ψ_P, τ̂_P, T, ω₀) = ∫_{G(F) \ G(𝔸)¹} Λ^T φ conj(Λ^T ψ)`.

Proof: all the integrals converge for `ω` in a common cone `W`
(`exists_integrable_twistedPairingIntegrand`). For `ω ∈ W` the constant terms drop out of the
relative truncations, the sum over `P ⊇ Q` is exchanged with the integral over `Q(F) \ G(𝔸)¹`,
and `sum_twistedPairingIntegrand_eq` leaves the term `Q = G`, which is the right-hand side. So
the constant function with that value agrees on `W` with the alternating sum of the `I_P`, and
`hasContinuationValue_sum` identifies its value at `ω₀` with the alternating sum of the
continuation values. -/
theorem sum_regularizedTruncatedInnerProduct_eq_integral {N d : ℕ}
    (rho : MatrixRepresentation G (Fin N)) (hsmooth : SmoothOfRelativeDimension d G.X.hom)
    (hrho : IsClosedSubgroup rho) (Kinf : Subgroup (InfiniteAdelicGroupPoints F G))
    (μ₁ : Measure (normOneSubgroup F G)) [μ₁.IsHaarMeasure] (Tp : V T)
    (hLG : ∀ SQ : Finset Roots, SQ ⊆ simpleFinset ν hG hi → ∀ φ' : Points → ℂ,
      (𝓕).IsAutomorphicOn hsmooth Kinf rho Q[SQ] φ' →
      ∀ Ω : Set Points, IsCompact Ω → ∀ (τ : ℝ) (S : Finset Roots),
        ratSpan (S : Set Roots) = ⊤ →
      ∃ r : ℝ, 0 ≤ r ∧ ∀ n : ℕ, ∃ B : ℝ, ∀ (a : intrinsicSubgroup F T) (R : ℝ), 0 ≤ R →
        (∀ χ ∈ S, |eval T χ (height hi hK hρ (positiveTorusMap F i a))| ≤ R) →
        (∀ β ∈ SQ, τ ≤ eval T β (height hi hK hρ (positiveTorusMap F i a))) →
        ∀ c ∈ Ω, ‖relativeTruncation hG hi D hK hρ SQ Tp φ' (positiveTorusMap F i a * c)‖ ≤
          B * Real.exp (r * R) *
            Real.exp (-(n : ℝ) * ∑ β ∈ SQ, eval T β (height hi hK hρ (positiveTorusMap F i a))))
    {φ ψ : Points → ℂ} (hφ : (𝓕).IsAutomorphicOn hsmooth Kinf rho (𝓕).top φ)
    (hψ : (𝓕).IsAutomorphicOn hsmooth Kinf rho (𝓕).top ψ) {ω₀ : V T →ₗ[ℝ] ℂ}
    (hv : ∀ SP ∈ (simpleFinset ν hG hi).powerset, ∃ v,
      HasRegularizedTruncatedInnerProduct hG hi D hK hρ μ₁ SP Tp
        ((𝓕).constantTerm Q[SP] φ) ((𝓕).constantTerm Q[SP] ψ) ω₀ v) :
    ∑ SP ∈ (simpleFinset ν hG hi).powerset,
        (-1 : ℂ) ^ ((simpleFinset ν hG hi).card - SP.card) *
          regularizedTruncatedInnerProduct hG hi D hK hρ μ₁ SP Tp
            ((𝓕).constantTerm Q[SP] φ) ((𝓕).constantTerm Q[SP] ψ) ω₀ =
      ∫ q : NormOneRationalQuotient F G,
          normOneTruncation hG hi D hK hρ Tp (fun x => φ x) q.out *
            (starRingEnd ℂ) (normOneTruncation hG hi D hK hρ Tp (fun x => ψ x) q.out)
        ∂(LeftCosetSpace.discreteQuotientMeasure (rationalNormOneSubgroup F G)
          (isDiscrete_rationalNormOneSubgroup F G) μ₁) := by
  classical
  have hroots : ((simpleFinset ν hG hi : Finset Roots) : Set Roots) = Δ := by
    ext α
    exact mem_simpleFinset hG hi
  have : Module.Finite ℝ (V T) := hi.isSplitSubtorus.1.finite_realCocharacterSpace
  have : FiniteDimensional ℂ (V T →ₗ[ℝ] ℂ) := Module.Finite.of_restrictScalars_finite ℝ ℂ _
  -- The full index, and the forms.
  have hQ : Q[(simpleFinset ν hG hi : Finset Roots)] = (𝓕).top := by
    apply Subtype.ext
    change ((simpleFinset ν hG hi : Finset Roots) : Set Roots) ∩ Δ = Δ
    rw [hroots, Set.inter_self]
  have hle : ∀ SP : Finset Roots, SP ⊆ simpleFinset ν hG hi → Q[SP] ≤ (𝓕).top := by
    intro SP hSP
    rw [← hQ]
    change (SP : Set Roots) ∩ Δ ⊆ ((simpleFinset ν hG hi : Finset Roots) : Set Roots) ∩ Δ
    exact Set.inter_subset_inter_left _ (Finset.coe_subset.mpr hSP)
  have hφinv : ∀ r ∈ rationalSubgroup F G, ∀ x, φ (r * x) = φ x :=
    (((𝓕).isAutomorphicOn_top_iff rho hsmooth
      (adelicDifferentialCommutator_of_smooth F G hsmooth) Kinf φ).mp hφ).1
  have hψinv : ∀ r ∈ rationalSubgroup F G, ∀ x, ψ (r * x) = ψ x :=
    (((𝓕).isAutomorphicOn_top_iff rho hsmooth
      (adelicDifferentialCommutator_of_smooth F G hsmooth) Kinf ψ).mp hψ).1
  have hφc : Continuous φ := hφ.2.1.1
  have hψc : Continuous ψ := hψ.2.1.1
  have hφP : ∀ SP : Finset Roots, SP ⊆ simpleFinset ν hG hi →
      (𝓕).IsAutomorphicOn hsmooth Kinf rho Q[SP] ((𝓕).constantTerm Q[SP] φ) :=
    fun SP hSP => constantTermAutomorphy F G (𝓕) Kinf rho hsmooth hrho _ _ (hle SP hSP) φ hφ
  have hψP : ∀ SP : Finset Roots, SP ⊆ simpleFinset ν hG hi →
      (𝓕).IsAutomorphicOn hsmooth Kinf rho Q[SP] ((𝓕).constantTerm Q[SP] ψ) :=
    fun SP hSP => constantTermAutomorphy F G (𝓕) Kinf rho hsmooth hrho _ _ (hle SP hSP) ψ hψ
  -- The common cone of convergence.
  choose C hC0 hC using fun x : (Σ SP : ((simpleFinset ν hG hi).powerset : Finset (Finset Roots)),
      ((SP : Finset Roots).powerset : Finset (Finset Roots))) =>
    exists_integrable_twistedPairingIntegrand hG hi hν D hK hρ rho hsmooth hrho Kinf μ₁
      (Finset.mem_powerset.mp x.2.2) (Finset.mem_powerset.mp x.1.2) Tp
      (fun φ' hφ' => hLG x.2.1
        ((Finset.mem_powerset.mp x.2.2).trans (Finset.mem_powerset.mp x.1.2)) φ' hφ')
      (hφP x.1.1 (Finset.mem_powerset.mp x.1.2)) (hψP x.1.1 (Finset.mem_powerset.mp x.1.2))
  obtain ⟨Cmax, hCmax⟩ := (Set.finite_range C).bddAbove
  let W : Set (V T →ₗ[ℝ] ℂ) := negativeCorootParameters ν D (max Cmax 0)
  have hWo : ∀ (n : ℕ) (e : (Fin n → ℂ) ≃ₗ[ℂ] (V T →ₗ[ℝ] ℂ)), IsOpen (e ⁻¹' W) :=
    fun n e => isOpen_preimage_negativeCorootParameters hG hi D _ e
  have hWne : W.Nonempty := negativeCorootParameters_nonempty hG hi hν D _
  have hint : ∀ ω ∈ W, ∀ SP ∈ (simpleFinset ν hG hi).powerset, ∀ SQ ∈ SP.powerset,
      Integrable (fun q : LeftCosetSpace (parabolicNormOneSubgroup i ν (SQ : Set Roots)) =>
        twistedPairingIntegrand hG hi D hK hρ SQ SP Tp ω ((𝓕).constantTerm Q[SP] φ)
          ((𝓕).constantTerm Q[SP] ψ) ((q.out : normOneSubgroup F G) : Points))
        (parabolicNormOneQuotientMeasure i ν (SQ : Set Roots) μ₁) := by
    intro ω hω SP hSP SQ hSQ
    have hle' : C ⟨⟨SP, hSP⟩, ⟨SQ, hSQ⟩⟩ ≤ max Cmax 0 :=
      (hCmax ⟨⟨⟨SP, hSP⟩, ⟨SQ, hSQ⟩⟩, rfl⟩).trans (le_max_left _ _)
    exact hC ⟨⟨SP, hSP⟩, ⟨SQ, hSQ⟩⟩ ω fun α => (hω α).trans_le (neg_le_neg hle')
  -- The constant terms drop out.
  have hdrop : ∀ SP ∈ (simpleFinset ν hG hi).powerset, ∀ SQ ∈ SP.powerset,
      ∀ ω : V T →ₗ[ℝ] ℂ,
      twistedPairingIntegrand hG hi D hK hρ SQ SP Tp ω ((𝓕).constantTerm Q[SP] φ)
          ((𝓕).constantTerm Q[SP] ψ) =
        twistedPairingIntegrand hG hi D hK hρ SQ SP Tp ω φ ψ :=
    fun SP hSP SQ hSQ ω => twistedPairingIntegrand_familyConstantTerm_of_rational hG hi hν D hK hρ
      (Finset.mem_powerset.mp hSQ) (Finset.mem_powerset.mp hSP) Tp ω hφc hφinv hψc hψinv
  -- The identity on the cone.
  have hkey : ∀ ω ∈ W, ∑ SP ∈ (simpleFinset ν hG hi).powerset,
      (-1 : ℂ) ^ ((simpleFinset ν hG hi).card - SP.card) *
        twistedTruncatedInnerProduct hG hi D hK hρ μ₁ SP Tp ((𝓕).constantTerm Q[SP] φ)
          ((𝓕).constantTerm Q[SP] ψ) ω =
      ∫ q : NormOneRationalQuotient F G,
          normOneTruncation hG hi D hK hρ Tp (fun x => φ x) q.out *
            (starRingEnd ℂ) (normOneTruncation hG hi D hK hρ Tp (fun x => ψ x) q.out)
        ∂(LeftCosetSpace.discreteQuotientMeasure (rationalNormOneSubgroup F G)
          (isDiscrete_rationalNormOneSubgroup F G) μ₁) := by
    intro ω hω
    have hint' : ∀ SP ∈ (simpleFinset ν hG hi).powerset, ∀ SQ ∈ SP.powerset,
        Integrable (fun q : LeftCosetSpace (parabolicNormOneSubgroup i ν (SQ : Set Roots)) =>
          twistedPairingIntegrand hG hi D hK hρ SQ SP Tp ω φ ψ
            ((q.out : normOneSubgroup F G) : Points))
          (parabolicNormOneQuotientMeasure i ν (SQ : Set Roots) μ₁) := by
      intro SP hSP SQ hSQ
      have h := hint ω hω SP hSP SQ hSQ
      rwa [hdrop SP hSP SQ hSQ ω] at h
    calc _ = ∑ SP ∈ (simpleFinset ν hG hi).powerset, ∑ SQ ∈ SP.powerset,
          (-1 : ℂ) ^ ((simpleFinset ν hG hi).card - SP.card) *
            ∫ q, twistedPairingIntegrand hG hi D hK hρ SQ SP Tp ω φ ψ
                ((q.out : normOneSubgroup F G) : Points)
              ∂(parabolicNormOneQuotientMeasure i ν (SQ : Set Roots) μ₁) := by
          refine Finset.sum_congr rfl fun SP hSP => ?_
          unfold twistedTruncatedInnerProduct
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun SQ hSQ => ?_
          rw [hdrop SP hSP SQ hSQ ω]
      _ = ∑ SQ ∈ (simpleFinset ν hG hi).powerset,
          ∑ SP ∈ (simpleFinset ν hG hi).powerset.filter (SQ ⊆ ·),
            (-1 : ℂ) ^ ((simpleFinset ν hG hi).card - SP.card) *
              ∫ q, twistedPairingIntegrand hG hi D hK hρ SQ SP Tp ω φ ψ
                  ((q.out : normOneSubgroup F G) : Points)
                ∂(parabolicNormOneQuotientMeasure i ν (SQ : Set Roots) μ₁) := by
          refine Finset.sum_comm' fun SP SQ => ?_
          simp only [Finset.mem_filter, Finset.mem_powerset]
          exact ⟨fun ⟨hP, hQP⟩ => ⟨⟨hP, hQP⟩, hQP.trans hP⟩, fun ⟨h, _⟩ => h⟩
      _ = ∑ SQ ∈ (simpleFinset ν hG hi).powerset,
          ∫ q, (if SQ = simpleFinset ν hG hi then
              twistedPairingIntegrand hG hi D hK hρ SQ SQ Tp ω φ ψ
                ((q.out : normOneSubgroup F G) : Points)
            else 0) ∂(parabolicNormOneQuotientMeasure i ν (SQ : Set Roots) μ₁) := by
          refine Finset.sum_congr rfl fun SQ hSQ => ?_
          calc _ = ∑ SP ∈ (simpleFinset ν hG hi).powerset.filter (SQ ⊆ ·),
                ∫ q, (-1 : ℂ) ^ ((simpleFinset ν hG hi).card - SP.card) *
                    twistedPairingIntegrand hG hi D hK hρ SQ SP Tp ω φ ψ
                      ((q.out : normOneSubgroup F G) : Points)
                  ∂(parabolicNormOneQuotientMeasure i ν (SQ : Set Roots) μ₁) :=
                Finset.sum_congr rfl fun SP _ => (integral_const_mul _ _).symm
            _ = ∫ q, ∑ SP ∈ (simpleFinset ν hG hi).powerset.filter (SQ ⊆ ·),
                  (-1 : ℂ) ^ ((simpleFinset ν hG hi).card - SP.card) *
                    twistedPairingIntegrand hG hi D hK hρ SQ SP Tp ω φ ψ
                      ((q.out : normOneSubgroup F G) : Points)
                  ∂(parabolicNormOneQuotientMeasure i ν (SQ : Set Roots) μ₁) :=
                (integral_finsetSum _ fun SP hSP =>
                  (hint' SP (Finset.mem_filter.mp hSP).1 SQ
                    (Finset.mem_powerset.mpr (Finset.mem_filter.mp hSP).2)).const_mul _).symm
            _ = _ := integral_congr_ae (Filter.Eventually.of_forall fun q =>
                sum_twistedPairingIntegrand_eq hG hi hν D hK hρ (Finset.mem_powerset.mp hSQ) Tp ω
                  φ ψ _)
      _ = ∫ q, twistedPairingIntegrand hG hi D hK hρ (simpleFinset ν hG hi)
              (simpleFinset ν hG hi) Tp ω φ ψ ((q.out : normOneSubgroup F G) : Points)
            ∂(parabolicNormOneQuotientMeasure i ν
              ((simpleFinset ν hG hi : Finset Roots) : Set Roots) μ₁) := by
          rw [Finset.sum_eq_single (simpleFinset ν hG hi)]
          · simp only [eq_self, ↓reduceIte]
          · intro SQ _ hne
            simp only [ite_eq_right hne, integral_zero]
          · intro h
            exact absurd (Finset.mem_powerset.mpr (Finset.Subset.refl _)) h
      _ = ∫ q : NormOneRationalQuotient F G,
            twistedPairingIntegrand hG hi D hK hρ (simpleFinset ν hG hi) (simpleFinset ν hG hi)
              Tp ω φ ψ ((q.out : normOneSubgroup F G) : Points)
            ∂(LeftCosetSpace.discreteQuotientMeasure (rationalNormOneSubgroup F G)
              (isDiscrete_rationalNormOneSubgroup F G) μ₁) :=
          integral_parabolicNormOneQuotient_simpleFinset hG hi hν μ₁
            (fun x : normOneSubgroup F G => twistedPairingIntegrand hG hi D hK hρ
              (simpleFinset ν hG hi) (simpleFinset ν hG hi) Tp ω φ ψ (x : Points))
      _ = _ := integral_congr_ae (Filter.Eventually.of_forall fun q =>
          twistedPairingIntegrand_simpleFinset_of_normOne hG hi hν D hK hρ Tp ω hφinv hψinv
            q.out)
  -- Continuation values.
  choose! v hv using hv
  have hval : ∀ SP ∈ (simpleFinset ν hG hi).powerset,
      regularizedTruncatedInnerProduct hG hi D hK hρ μ₁ SP Tp ((𝓕).constantTerm Q[SP] φ)
        ((𝓕).constantTerm Q[SP] ψ) ω₀ = v SP :=
    fun SP hSP => regularizedTruncatedInnerProduct_eq hG hi hν D hK hρ μ₁
      (Finset.mem_powerset.mp hSP) Tp _ _ (hv SP hSP)
  have hgoal : ∑ SP ∈ (simpleFinset ν hG hi).powerset,
      (-1 : ℂ) ^ ((simpleFinset ν hG hi).card - SP.card) *
        regularizedTruncatedInnerProduct hG hi D hK hρ μ₁ SP Tp ((𝓕).constantTerm Q[SP] φ)
          ((𝓕).constantTerm Q[SP] ψ) ω₀ =
      ∑ SP ∈ (simpleFinset ν hG hi).powerset,
        (-1 : ℂ) ^ ((simpleFinset ν hG hi).card - SP.card) * v SP :=
    Finset.sum_congr rfl fun SP hSP => by rw [hval SP hSP]
  rw [hgoal]
  have hsumv := hasContinuationValue_sum (X := V T →ₗ[ℝ] ℂ) (simpleFinset ν hG hi).powerset
    (J := fun SP ω => twistedTruncatedInnerProduct hG hi D hK hρ μ₁ SP Tp
      ((𝓕).constantTerm Q[SP] φ) ((𝓕).constantTerm Q[SP] ψ) ω)
    (C := fun SP => {ω | IsTwistedTruncatedInnerProductConvergent hG hi D hK hρ μ₁ SP Tp
      ((𝓕).constantTerm Q[SP] φ) ((𝓕).constantTerm Q[SP] ψ) ω})
    (fun SP hSP => isConvexHolomorphicOn_twistedTruncatedInnerProduct hG hi hν D hK hρ μ₁
      (Finset.mem_powerset.mp hSP) Tp _ _)
    (fun SP => (-1 : ℂ) ^ ((simpleFinset ν hG hi).card - SP.card)) (v := v)
    (fun SP hSP => (hasRegularizedTruncatedInnerProduct_iff hG hi D hK hρ μ₁ SP Tp _ _ ω₀
      (v SP)).mp (hv SP hSP))
    (J' := fun _ => ∫ q : NormOneRationalQuotient F G,
          normOneTruncation hG hi D hK hρ Tp (fun x => φ x) q.out *
            (starRingEnd ℂ) (normOneTruncation hG hi D hK hρ Tp (fun x => ψ x) q.out)
        ∂(LeftCosetSpace.discreteQuotientMeasure (rationalNormOneSubgroup F G)
          (isDiscrete_rationalNormOneSubgroup F G) μ₁))
    (C' := Set.univ) hWo hWne (fun ω hω SP hSP => hint ω hω SP hSP) (Set.subset_univ _)
    (fun ω hω => (hkey ω hω).symm)
  have hconst : IsConvexHolomorphicOn (fun _ : V T →ₗ[ℝ] ℂ =>
      ∫ q : NormOneRationalQuotient F G,
          normOneTruncation hG hi D hK hρ Tp (fun x => φ x) q.out *
            (starRingEnd ℂ) (normOneTruncation hG hi D hK hρ Tp (fun x => ψ x) q.out)
        ∂(LeftCosetSpace.discreteQuotientMeasure (rationalNormOneSubgroup F G)
          (isDiscrete_rationalNormOneSubgroup F G) μ₁)) Set.univ :=
    fun n e => ⟨by rw [Set.preimage_univ]; exact convex_univ, differentiableOn_const _⟩
  have hc := HasContinuationValue.of_mem_isOpen hconst hsumv (W := Set.univ)
    (fun n e => by rw [Set.preimage_univ]; exact isOpen_univ) (Set.subset_univ _)
    (Set.mem_univ ω₀)
  exact HasContinuationValue.unique hconst hsumv hc

/-- **Lapid 2011, Lemma 5 (1) (p.321)**, from the rapid decay of relative truncations
(`RelativeTruncationRapidDecayStatement`). The threshold `c₀` is the one of
`relativeTruncation_positiveTorusMap_mul_decay_of_rapidDecay`. -/
theorem regularizedTruncatedInnerProductAlternatingSum_of_rapidDecay
    (h : RelativeTruncationRapidDecayStatement) :
    RegularizedTruncatedInnerProductAlternatingSumStatement := by
  intro F _ _ G _ _ T i _ ν hG hi hν fam D hρ K hKmax hK₀ hKstd hKpos N d rho hsmooth hrho μ₁
    hμ₁ Kinf μQ
  let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  obtain ⟨c₀, hc₀⟩ := relativeTruncation_positiveTorusMap_mul_decay_of_rapidDecay h hG hi hν D hρ
    hKmax hK₀ hKstd hKpos rho hsmooth hrho
  refine ⟨c₀, fun φ ψ hφ hψ Tp hTp ω₀ hv => ?_⟩
  exact sum_regularizedTruncatedInnerProduct_eq_integral hG hi hν D hK₀ hρ rho hsmooth hrho Kinf
    μ₁ Tp (fun SQ hSQ φ' hφ' => hc₀ SQ hSQ φ' hφ' Tp hTp) hφ hψ hv

end Langlands.Global.ArthurTruncation
