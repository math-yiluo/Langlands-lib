import Langlands.LinearAlgebra.ArthurCombinatoricsSigma
import Langlands.GroupScheme.Rational.ArthurRelativeCombinatorics
import Langlands.Global.AdelicConstantTermAutomorphyProof
import Langlands.Global.AdelicParabolicCuspidalVanishingReduction
import Langlands.Global.AdelicStandardParabolicFamilyConstruction
import Langlands.Global.AdelicHarishChandraDecomposition
import Langlands.Global.ArthurTruncation

/-! # The cone of the twisted integrals of truncated forms

Lapid 2011, §5.2 (p.320): for `φ ∈ 𝒜_P` the `Q`-term of the `ω`-twisted integral
`I_P(φ, ψ, τ̂_P, T, ω)` is the integral over `Q(F) \ G(𝔸)¹` of `Λ^{T,Q}φ · conj(Λ^{T,Q}ψ) ·
e^{⟨ω, H_Q⟩} · τ_Q^P(H_Q − T) · τ̂_P(H_P − T)`. This module collects the elementary facts behind its
convergence for `Re ω` deep in the negative chamber.

* `ArthurCombinatorics.weightCoordinate_pos_of_tau_tauHat` and its concrete form
  `ArthurRelative.weight_pos_of_tau_tauHat`: on the support of `τ_Q^P(H) τ̂_P(H)` every weight
  `ϖ_α(H)`, `α ∈ Δ_0 ∖ Δ_0^Q`, is positive. In the coordinates `H_Q = ∑_α ϖ_α(H) (α^∨)_Q` of
  `𝔞_Q^G` the cut-off is therefore contained in the positive orthant.
* `ArthurCombinatorics.apply_levelProjection_coroot_le` and its concrete form
  `ArthurRelative.re_apply_levelProjection_realCoroot_le`: if `Re ω(β^∨) ≤ 0` for the simple
  roots `β` of `Q`, then `Re ω((α^∨)_Q) ≤ Re ω(α^∨)` for the other simple roots `α`.
* `ArthurTruncation.negativeCorootParameters`: the parameters with `Re ω(α^∨) < −C` for all
  `α ∈ Δ_0`, a nonempty set open in every complex linear coordinate system.
* `ArthurTruncation.relativeTruncation_familyConstantTerm`: for a continuous `φ` left invariant
  under `U_P(𝔸) M_P(F)` and `Q ⊆ P`, `Λ^{T,Q}φ = Λ^{T,Q}φ_Q`; both only involve the constant terms
  of `φ` along parabolic subgroups contained in `Q`. -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.ArthurCombinatorics

open Finset

variable {I M N : Type*} [DecidableEq I] [Finite I] [AddCommGroup M] [Module ℝ M]
  [AddCommGroup N] [Module ℝ N] {P : RootPairing I ℝ M N} [P.IsRootSystem]
  [P.IsCrystallographic] (b : P.Base)

/-- **Positivity of the weights on the support of `τ_Q^P τ̂_P^S`.** For `Θ_Q ⊆ Θ_P ⊆ S` in a
base, if `τ_Q^P(H) ≠ 0` and `τ̂_P^S(H) ≠ 0`, then `ϖ^S_k(H) > 0` for every `k ∈ S ∖ Θ_Q`. -/
theorem weightCoordinate_pos_of_tau_tauHat {ΘQ ΘP S : Finset I} (hQP : ΘQ ⊆ ΘP) (hPS : ΘP ⊆ S)
    (hS : S ⊆ b.support) {H : N} (ht : tau P ΘQ ΘP H ≠ 0) (hth : tauHat P ΘP S H ≠ 0)
    {k : I} (hk : k ∈ S) (hkQ : k ∉ ΘQ) : 0 < weightCoordinate P S k H := by
  have ht' : ∀ j ∈ ΘP \ ΘQ, 0 < P.root' j (levelProjection P ΘQ H) := by
    by_contra h
    exact ht (by simp only [tau, h, ↓reduceIte])
  have hth' : ∀ j ∈ S \ ΘP, 0 < weightCoordinate P S j H := by
    by_contra h
    exact hth (by simp only [tauHat, h, ↓reduceIte])
  by_cases hkP : k ∈ ΘP
  · have hP : ΘP ⊆ b.support := hPS.trans hS
    have h1 : 0 < weightCoordinate P ΘP k (levelProjection P ΘQ H) := by
      refine weightCoordinate_pos b hP hkP (fun j hj => ?_) (ht' k (mem_sdiff.mpr ⟨hkP, hkQ⟩))
      by_cases hjQ : j ∈ ΘQ
      · rw [root'_levelProjection_eq_zero b (hQP.trans hP) H hjQ]
      · exact (ht' j (mem_sdiff.mpr ⟨hj, hjQ⟩)).le
    rw [weightCoordinate_levelProjection b hQP hP hkP hkQ H] at h1
    exact h1.trans_le (weightCoordinate_le_of_subset b hPS hS hkP fun j hj => (hth' j hj).le)
  · exact hth' k (mem_sdiff.mpr ⟨hk, hkP⟩)

/-- **The projected coroots are more negative.** If a linear form `f` is `≤ 0` on the coroots of
`Θ`, then `f((α_k^∨)_Θ) ≤ f(α_k^∨)` for every simple root `k ∉ Θ`, where `(α_k^∨)_Θ` is the
`levelProjection` of `α_k^∨`. -/
theorem apply_levelProjection_coroot_le {Θ : Finset I} (hΘ : Θ ⊆ b.support) {k : I}
    (hk : k ∈ b.support) (hkΘ : k ∉ Θ) (f : N →ₗ[ℝ] ℝ) (hf : ∀ j ∈ Θ, f (P.coroot j) ≤ 0) :
    f (levelProjection P Θ (P.coroot k)) ≤ f (P.coroot k) := by
  rw [levelProjection_apply, map_sub, map_sum]
  simp only [map_smul, smul_eq_mul]
  have h : 0 ≤ ∑ j : Θ, weightCoordinate P Θ j (P.coroot k) * f (P.coroot j) :=
    sum_nonneg fun j _ => mul_nonneg_of_nonpos_of_nonpos
      (weightCoordinate_coroot_nonpos b hΘ j hk hkΘ) (hf j j.2)
  linarith

end Langlands.ArthurCombinatorics

namespace Langlands.GroupScheme.ArthurRelative

open RealTorusSpace RelativeRootSystem
open scoped Classical

variable {k : Type} [Field k] {T : CommGroupScheme (Spec (CommRingCat.of k))}
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
  {i : T.toGrp ⟶ G} [Mono i.hom.hom.left]
  (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i) {ν : cocharacterLattice T}
  (D : RelativeRootReflectionData i)

local notation "Roots" => characterLattice T
local notation "Δ" => simpleRelativeRoots i ν

/-- **Positivity of the weights on the support of `τ_Q^P τ̂_P`.** For standard parabolic
subgroups `Q ⊆ P` (`Δ_0^Q = SQ ⊆ SP = Δ_0^P`) and `H ∈ 𝔞_0`, if `τ_Q^P(H) ≠ 0` and
`τ̂_P(H) ≠ 0`, then `ϖ_α(H) > 0` for every simple root `α ∉ SQ`, where `ϖ_α` is the weight of
`G` (`weight … Δ_0 α`). -/
theorem weight_pos_of_tau_tauHat (hν : IsGenericCocharacter i ν) {SQ SP : Set Roots}
    (hQP : SQ ⊆ SP) (hP : SP ⊆ Δ) {H : V T} (ht : tau hG hi ν D SQ SP H ≠ 0)
    (hth : tauHat hG hi ν D SP Δ H ≠ 0) {α : Roots} (hα : α ∈ Δ) (hαQ : α ∉ SQ) :
    0 < weight hG hi ν D Δ α H := by
  have := finite_indivisibleRoots hG hi
  have hαi : α ∈ RelativeRoot.indivisibleRoots i :=
    simpleRelativeRoots_subset_indivisibleRoots hG hi ν hα
  rw [show weight hG hi ν D Δ α H = _ from weight_coe hG hi ν D Δ ⟨α, hαi⟩ H]
  unfold tau at ht
  unfold tauHat at hth
  have hPΔ : standardIndex hG hi ν SP ⊆ standardIndex hG hi ν Δ := standardIndex_mono hG hi ν hP
  refine ArthurCombinatorics.weightCoordinate_pos_of_tau_tauHat (base hG hi hν D)
    (standardIndex_mono hG hi ν hQP) hPΔ
    (standardIndex_simpleRelativeRoots hG hi D hν).le ht hth ?_ ?_
  · exact (mem_standardIndex hG hi ν).mpr ⟨hα, hα⟩
  · intro h
    exact hαQ ((mem_standardIndex hG hi ν).mp h).2

/-- The projection of the coroot `α^∨` of a simple root `α` to `𝔞_Q` is the abstract
projection of the coroot of the root pairing. -/
theorem levelProjection_realCoroot (J : Set Roots) {α : Roots}
    (hα : α ∈ RelativeRoot.indivisibleRoots i) :
    levelProjection hG hi ν D J (D.realCoroot ⟨α, hα.1⟩) =
      (ArthurCombinatorics.levelProjection (rootPairing hG hi D) (standardIndex hG hi ν J)
        ((rootPairing hG hi D).coroot ⟨α, hα⟩) : V T) := by
  rw [levelProjection_eq]
  have h : toCorootSpan hG hi D (D.realCoroot ⟨α, hα.1⟩) = (rootPairing hG hi D).coroot ⟨α, hα⟩ :=
    toCorootSpan_apply_coe hG hi D ((rootPairing hG hi D).coroot ⟨α, hα⟩)
  rw [h, rootPairing_coroot, sub_self, zero_add]

/-- **The projected coroots are more negative.** For `SQ ⊆ Δ_0`, a simple root `α ∉ SQ` and
`ω ∈ 𝔞_{0,ℂ}^*` with `Re ω(β^∨) ≤ 0` for every `β ∈ SQ`:
`Re ω((α^∨)_Q) ≤ Re ω(α^∨)`, with `(α^∨)_Q = levelProjection … SQ α^∨`. -/
theorem re_apply_levelProjection_realCoroot_le (hν : IsGenericCocharacter i ν) {SQ : Set Roots}
    (hQ : SQ ⊆ Δ) {α : Roots} (hα : α ∈ Δ) (hαQ : α ∉ SQ) (ω : V T →ₗ[ℝ] ℂ)
    (hω : ∀ (β : Roots) (hβ : β ∈ SQ),
      (ω (D.realCoroot ⟨β, simpleRelativeRoots_subset_relativeRoots i ν (hQ hβ)⟩)).re ≤ 0) :
    (ω (levelProjection hG hi ν D SQ
        (D.realCoroot ⟨α, simpleRelativeRoots_subset_relativeRoots i ν hα⟩))).re ≤
      (ω (D.realCoroot ⟨α, simpleRelativeRoots_subset_relativeRoots i ν hα⟩)).re := by
  have := finite_indivisibleRoots hG hi
  have hαi : α ∈ RelativeRoot.indivisibleRoots i :=
    simpleRelativeRoots_subset_indivisibleRoots hG hi ν hα
  let f : D.realCorootSpan →ₗ[ℝ] ℝ :=
    Complex.reLm.comp (ω.comp D.realCorootSpan.subtype)
  have hf : ∀ y : D.realCorootSpan, f y = (ω (y : V T)).re := fun y => rfl
  have key := ArthurCombinatorics.apply_levelProjection_coroot_le (base hG hi hν D)
    (standardIndex_subset_support hG hi D hν SQ) ((mem_support_base hG hi hν D).mpr hα)
    (k := ⟨α, hαi⟩) (fun h => hαQ ((mem_standardIndex hG hi ν).mp h).2) f (fun j hj => by
      rw [hf, rootPairing_coroot]
      exact hω j.1 ((mem_standardIndex hG hi ν).mp hj).2)
  rw [hf, hf, rootPairing_coroot] at key
  rw [levelProjection_realCoroot hG hi D SQ hαi]
  exact key

end Langlands.GroupScheme.ArthurRelative

namespace Langlands.Global.ArthurTruncation

open scoped Classical

open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace AdelicGroupPoints
  Langlands.Automorphic.GroupSchemeFunctions ArthurParabolicSpaces

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom] {T : CommGroupScheme (Spec (CommRingCat.of F))}
  {i : T.toGrp ⟶ G} [Mono i.hom.hom.left] {ν : cocharacterLattice T}
  (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
  (hν : IsGenericCocharacter i ν) (D : RelativeRootReflectionData i)
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact (Standard.parabolicHom i ν ∅) K)
  (hρ : Function.Bijective (restrictToTorus F i ν ∅))

local notation "Roots" => characterLattice T
local notation "Δ" => simpleRelativeRoots i ν
local notation "Points" => AdelicGroupPoints F G

section Parameters

variable (ν) in
/-- The parameters `ω ∈ 𝔞_{0,ℂ}^* = Hom_ℝ(𝔞_0, ℂ)` with `Re ω(α^∨) < −C` for every simple root
`α ∈ Δ_0`. -/
def negativeCorootParameters (C : ℝ) : Set (V T →ₗ[ℝ] ℂ) :=
  {ω | ∀ α : Δ,
    (ω (D.realCoroot ⟨α.1, simpleRelativeRoots_subset_relativeRoots i ν α.2⟩)).re < -C}

omit [NumberField F] [LocallyOfFiniteType G.X.hom] in
include hG hi in
/-- `negativeCorootParameters ν D C` is open in every complex linear coordinate system. -/
theorem isOpen_preimage_negativeCorootParameters (C : ℝ) {n : ℕ}
    (e : (Fin n → ℂ) ≃ₗ[ℂ] (V T →ₗ[ℝ] ℂ)) :
    IsOpen (e ⁻¹' negativeCorootParameters ν D C) := by
  have hfin : Finite Δ :=
    ((ArthurRelative.finite_relativeRoots hG hi).subset
      (simpleRelativeRoots_subset_relativeRoots i ν)).to_subtype
  have h : e ⁻¹' negativeCorootParameters ν D C =
      ⋂ α : Δ, {z : Fin n → ℂ |
        (e z (D.realCoroot ⟨α.1, simpleRelativeRoots_subset_relativeRoots i ν α.2⟩)).re < -C} := by
    ext z
    simp [negativeCorootParameters]
  rw [h]
  refine isOpen_iInter_of_finite fun α => ?_
  let v : V T := D.realCoroot ⟨α.1, simpleRelativeRoots_subset_relativeRoots i ν α.2⟩
  let L : (Fin n → ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun z => e z v
      map_add' := fun z w => by simp
      map_smul' := fun c z => by simp }
  exact isOpen_lt (Complex.continuous_re.comp L.continuous_of_finiteDimensional)
    continuous_const

omit [NumberField F] [LocallyOfFiniteType G.X.hom] in
include hG hi hν in
/-- `negativeCorootParameters ν D C` is nonempty: it contains `−(|C| + 1) ∑_{α ∈ Δ_0} ϖ_α`. -/
theorem negativeCorootParameters_nonempty (C : ℝ) :
    (negativeCorootParameters ν D C).Nonempty := by
  let w : V T →ₗ[ℝ] ℝ := ∑ β ∈ simpleFinset ν hG hi,
    ArthurRelative.weight hG hi ν D (simpleRelativeRoots i ν) β
  have hw : ∀ α : Δ,
      w (D.realCoroot ⟨α.1, simpleRelativeRoots_subset_relativeRoots i ν α.2⟩) = 1 := by
    intro α
    simp only [w, LinearMap.sum_apply]
    rw [Finset.sum_eq_single α.1]
    · rw [ArthurRelative.weight_coroot hG hi D hν le_rfl α.2
        ⟨α.1, simpleRelativeRoots_subset_relativeRoots i ν α.2⟩ α.2]
      simp
    · intro β hβ hβα
      rw [ArthurRelative.weight_coroot hG hi D hν le_rfl ((mem_simpleFinset hG hi).mp hβ)
        ⟨α.1, simpleRelativeRoots_subset_relativeRoots i ν α.2⟩ α.2]
      simp [hβα]
    · intro h
      exact absurd ((mem_simpleFinset hG hi).mpr α.2) h
  refine ⟨Complex.ofRealCLM.toLinearMap.comp ((-(|C| + 1)) • w), fun α => ?_⟩
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, hw α, smul_eq_mul, mul_one,
    ContinuousLinearMap.coe_coe, Complex.ofRealCLM_apply, Complex.ofReal_re]
  linarith [le_abs_self C]

end Parameters

section ConstantTerm

local notation "𝓕" => StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν

omit [IsAffineHom G.X.hom] in
private theorem subgroupConstantTerm_congr' [IsAffine G.X.left]
    {H : GroupScheme (Spec (CommRingCat.of F))} [IsAffine H.X.left] {j j' : H ⟶ G}
    {hj : IsClosedImmersion j.hom.hom.left} {hj' : IsClosedImmersion j'.hom.hom.left}
    (h : j = j') : subgroupConstantTerm F j = subgroupConstantTerm F j' := by
  subst h
  rfl

/-- The constant term along the standard parabolic `Δ_0^P = S ⊆ Δ_0` used by the truncation
operators is the constant term of the canonical standard parabolic family. -/
theorem constantTerm_eq_standardFamily_constantTerm [IsAffine G.X.left] {S : Finset Roots}
    (hS : S ⊆ simpleFinset ν hG hi) (φ : Points → ℂ) :
    constantTerm F i ν (S : Set Roots) φ = (𝓕).constantTerm ((𝓕).finsetIndex S) φ := by
  have hSΔ : (S : Set Roots) ∩ Δ = S :=
    Set.inter_eq_left.mpr fun _ h => (mem_simpleFinset hG hi).mp (hS h)
  have h1 : (𝓕).constantTerm ((𝓕).finsetIndex S) φ =
      constantTerm F i ν ((S : Set Roots) ∩ Δ) φ := by
    have e : ((𝓕).iU ((𝓕).finsetIndex S) ≫ (𝓕).p ((𝓕).finsetIndex S) :
        (𝓕).U ((𝓕).finsetIndex S) ⟶ G) =
        Standard.unipotentHom i ν ((S : Set Roots) ∩ Δ) :=
      Standard.unipotentToParabolic_comp i ν _
    unfold StandardParabolicFamily.constantTerm
    exact congrFun (subgroupConstantTerm_congr' e) φ
  rw [h1, hSΔ]

/-- **`Λ^{T,Q}φ = Λ^{T,Q}φ_Q`.** For standard parabolic subgroups `Q ⊆ P`
(`Δ_0^Q = SQ ⊆ SP = Δ_0^P`) and a continuous function `φ` on `U_P(𝔸) M_P(F) \ G(𝔸)`, the
relative truncation of `φ` along `Q` equals that of its constant term `φ_Q`: both only involve
the constant terms along the standard parabolic subgroups `R ⊆ Q`, and `(φ_Q)_R = φ_R`. -/
theorem relativeTruncation_familyConstantTerm [IsAffine G.X.left] {SQ SP : Finset Roots}
    (hQP : SQ ⊆ SP) (hP : SP ⊆ simpleFinset ν hG hi) (Tp : V T) {φ : Points → ℂ}
    (hc : Continuous φ)
    (hinv : IsLeftInvariantUnder F G (parabolicQuotientSubgroup F ((𝓕).p ((𝓕).finsetIndex SP))
      ((𝓕).iU ((𝓕).finsetIndex SP)) ((𝓕).l ((𝓕).finsetIndex SP))) φ) :
    relativeTruncation hG hi D hK hρ SQ Tp ((𝓕).constantTerm ((𝓕).finsetIndex SQ) φ) =
      relativeTruncation hG hi D hK hρ SQ Tp φ := by
  have hle (A B : Finset Roots) (h : A ⊆ B) : (𝓕).finsetIndex A ≤ (𝓕).finsetIndex B := by
    change (A : Set Roots) ∩ Δ ⊆ (B : Set Roots) ∩ Δ
    exact Set.inter_subset_inter_left _ (Finset.coe_subset.mpr h)
  have hct : ∀ SR ∈ SQ.powerset, constantTerm F i ν (SR : Set Roots)
      ((𝓕).constantTerm ((𝓕).finsetIndex SQ) φ) = constantTerm F i ν (SR : Set Roots) φ := by
    intro SR hSR
    have hRQ : SR ⊆ SQ := Finset.mem_powerset.mp hSR
    have hR : SR ⊆ simpleFinset ν hG hi := hRQ.trans (hQP.trans hP)
    rw [constantTerm_eq_standardFamily_constantTerm hG hi hν hR,
      constantTerm_eq_standardFamily_constantTerm hG hi hν hR]
    exact (𝓕).constantTerm_constantTerm_of_le_of_rationalParabolicInvariant (hle SR SQ hRQ) hc
      (fun x hx g => hinv x
        ((𝓕).rationalImage_le_parabolicQuotientSubgroup_of_le (hle SR SP (hRQ.trans hQP)) hx) g)
  funext x
  unfold relativeTruncation
  refine Finset.sum_congr rfl fun SR hSR => ?_
  rw [hct SR hSR]

end ConstantTerm

end Langlands.Global.ArthurTruncation
