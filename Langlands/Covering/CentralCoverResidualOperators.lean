import Langlands.Covering.CentralCoverChamberEmbedding
import Langlands.Covering.CentralCoverTranslatedComponents

/-! # Weighted residual operators on a finite central covering -/

noncomputable section

universe u v

open AlgebraicGeometry CategoryTheory MeasureTheory Filter Set ContinuousLinearMap
open scoped BigOperators CategoryTheory.MonObj Classical ENNReal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

namespace Langlands.Covering.CentralCover

open Langlands.GroupScheme Langlands.Global AdelicGroupPoints AdelicSubgroupPoints
  StandardConstantTerm StandardParabolicFamily WeightedSiegel HarishChandraDecomposition

/-- Polynomial residuals computed by operators on an \(L^2\) space agree
with the pointwise residuals of the representative formulas. -/
theorem coverResidualOperator_ae {E : Type*} [Group E] [MeasurableSpace E] {ν : Measure E}
    (L : ℕ → Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν) (b : E) (φ : E → ℂ) (a : Lp ℂ 2 ν)
    (hL : ∀ q, L q a =ᵐ[ν] fun x => φ (b ^ q * x)) {m : ℕ} (p : Fin m → ℂ) :
    residualOperator L p a =ᵐ[ν] coverResidualFun b p φ := by
  unfold residualOperator coverResidualFun
  rw [add_apply, sum_apply]
  have hall : ∀ᵐ x ∂ν, ∀ q : Fin m, ((p q • L q) a : E → ℂ) x = p q * φ (b ^ (q : ℕ) * x) := by
    rw [ae_all_iff]
    intro q
    filter_upwards [Lp.coeFn_smul (p q) (L q a), hL q] with x h1 h2
    rw [smul_apply, h1, Pi.smul_apply, h2, smul_eq_mul]
  filter_upwards [Lp.coeFn_add (L m a) (∑ q, (p q • L q) a),
    coeFn_finset_sum_ae Finset.univ (fun q => (p q • L q) a), hL m, hall] with x h1 h2 h3 h4
  rw [h1, Pi.add_apply, h2, h3, Finset.sum_apply]
  exact congrArg _ (Finset.sum_congr rfl fun q _ => h4 q)

private theorem ae_sum_of_components {E P : Type*} [MeasurableSpace E] {ν : Measure E}
    [Fintype P] (T : P → (Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν))
    (hTsum : ∑ P, T P = ContinuousLinearMap.id ℂ _) (v : Lp ℂ 2 ν) {f : E → ℂ}
    (hfv : f =ᵐ[ν] v) (φ : P → E → ℂ) (hφT : ∀ P, φ P =ᵐ[ν] T P v) :
    f =ᵐ[ν] fun x => ∑ P, φ P x := by
  have hv : v = ∑ P, T P v := by rw [← sum_apply, hTsum, ContinuousLinearMap.id_apply]
  have hall : ∀ᵐ x ∂ν, ∀ P, φ P x = (T P v : E → ℂ) x := ae_all_iff.mpr hφT
  filter_upwards [hfv, coeFn_finset_sum_ae (m := ν) Finset.univ (fun P => T P v), hall] with x h1 h2 h3
  calc
    f x = ((∑ P, T P v : Lp ℂ 2 ν) : E → ℂ) x := h1.trans (congrArg (fun u : Lp ℂ 2 ν => u x) hv)
    _ = ∑ P, φ P x := by
      rw [h2, Finset.sum_apply]
      exact Finset.sum_congr rfl fun P _ => (h3 P).symm

private theorem restrict_norm_eq {E : Type*} [MeasurableSpace E] {ν : Measure E}
    {f : E → ℂ} {a : Lp ℂ 2 ν} (ha : f =ᵐ[ν] a) (S : Set E) :
    ‖LpToLpRestrictCLM E ℂ ℂ ν 2 S a‖ = lpNorm f 2 (ν.restrict S) := by
  rw [Lp.norm_def, lpNorm, eLpNorm_congr_ae
    ((LpToLpRestrictCLM_coeFn ℂ S a).trans (ae_restrict_of_ae ha.symm))]

private theorem norm_le_of_ae_bound {E P O : Type*} [MeasurableSpace E] {ν : Measure E}
    [Fintype P] [Fintype O] {I : P → Type*} [∀ p, Fintype (I p)] (v : Lp ℂ 2 ν)
    {f : E → ℂ} (hfv : f =ᵐ[ν] v) (φ : P → E → ℂ) (T : P → Lp ℂ 2 ν)
    (hφT : ∀ p, φ p =ᵐ[ν] T p) (box pos : P → O → Set E)
    (R : ∀ p, O → I p → Lp ℂ 2 ν) (res : ∀ p, O → I p → E → ℂ)
    (hr : ∀ p ε k, R p ε k =ᵐ[ν] res p ε k) {C : ℝ}
    (hle : lpNorm f 2 ν ≤ C * ∑ p, ∑ ε, (lpNorm (φ p) 2 (ν.restrict (box p ε)) +
      ∑ k, lpNorm (res p ε k) 2 (ν.restrict (pos p ε)))) :
    ‖v‖ ≤ C * ∑ p, ∑ ε, (‖LpToLpRestrictCLM E ℂ ℂ ν 2 (box p ε) (T p)‖ +
      ∑ k, ‖LpToLpRestrictCLM E ℂ ℂ ν 2 (pos p ε) (R p ε k)‖) := by
  have hnorm : ‖v‖ = lpNorm f 2 ν := by rw [Lp.norm_def, lpNorm, eLpNorm_congr_ae hfv]
  rw [hnorm]
  refine hle.trans (le_of_eq ?_)
  congr 1
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun ε _ => ?_
  exact congrArg₂ (· + ·) (restrict_norm_eq (hφT p) (box p ε)).symm
    (Finset.sum_congr rfl fun k _ => (restrict_norm_eq (hr p ε k).symm (pos p ε)).symm)

namespace CoverStandardRadicalLifts

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffine G.X.left]
  [LocallyOfFiniteType G.X.hom] {𝓕 : StandardParabolicFamily F G}
  {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {π : E →* AdelicGroupPoints F G} (hπ : IsFiniteCentralCovering π)
  {σ : AdelicGroupPoints.rationalSubgroup F G →* E}
  (j : CoverStandardRadicalLifts 𝓕 π σ)

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩

local notation "A" => AdelicGroupPoints F G
local notation "Idx" => StandardIndex F G 𝓕.i 𝓕.ν
local notation "Δ" => simpleRelativeRoots 𝓕.i 𝓕.ν
local notation "V[" J "]" => adelicPoints F G (standardUnipotent 𝓕.i 𝓕.ν (Subtype.val J))
local notation "p₀" => Standard.parabolicHom 𝓕.i 𝓕.ν ∅
local notation "mW[" W "]" => coverStandardWeightedHaar 𝓕.i 𝓕.ν hπ W

variable {K : Subgroup (AdelicGroupPoints F G)}
  (hK : IsIwasawaCompact (Standard.parabolicHom 𝓕.i 𝓕.ν ∅) K)
  [Fintype (simpleRelativeRoots 𝓕.i 𝓕.ν)] [DecidableEq (simpleRelativeRoots 𝓕.i 𝓕.ν)] {r : ℕ}
  (e : RealCharacterDual F (Standard.parabolicScheme 𝓕.i 𝓕.ν ∅) ≃L[ℝ]
    ((simpleRelativeRoots 𝓕.i 𝓕.ν → ℝ) × (Fin r → ℝ)))

local notation "coords" => (chamberCoords hK e ∘ π)
local notation "Parts" => {P : Finset (characterLattice 𝓕.T) // P ∈ 𝓕.simpleRootFinset.powerset}
local notation "J[" P "]" => 𝓕.finsetIndex (Subtype.val (P : Parts))
local notation "roots[" P "]" => (fun β : Δ => Subtype.val β ∈ Subtype.val J[P])
local notation "Dir[" P "]" => ({β : Δ // ¬ roots[P] β} ⊕ Fin r)

/-- The weighted operator norm bound by box restrictions of the components
and positive-region restrictions of their polynomial residuals. -/
def CoverResidualOperatorsStatement : Prop :=
  ∀ (hσ : IsRationalLift π σ),
    ∀ (a : Δ → E) (z : Fin r → E),
      (∀ β x, coords (a β * x) = coords x + (Pi.single β 1, 0)) →
      (∀ l x, coords (z l * x) = coords x + (0, Pi.single l 1)) →
      (∀ (P : Parts) β, ¬ roots[P] β → IsLiftedLeviNormalizingPoint (π := π) J[P] (a β)) →
      (∀ (P : Parts) l, IsLiftedLeviNormalizingPoint (π := π) J[P] (z l)) →
    ∀ (τ : Δ → ℝ) (M : ℝ),
    ∃ R₀ : ℝ, 0 ≤ R₀ ∧ ∀ (ra : Δ → ℝ) (rb : Fin r → ℝ),
      (∀ β, R₀ ≤ ra β) → (∀ l, R₀ ≤ rb l) →
    let μW := mW[siegelWeight (chamberCoords hK e) ra rb τ]
    let B := Lp ℂ 2 μW
    ∃ (T : Parts → (B →L[ℂ] B)) (L : ∀ P : Parts, (Fin r → Bool) → Dir[P] → ℕ → (B →L[ℂ] B)),
      (∀ P (v : B) (f : E → ℂ), Measurable f → f =ᵐ[μW] v →
        T P v =ᵐ[μW] j.foldedComponent hσ P.val f) ∧
      (∀ P ε k q (v : B) (f : E → ℂ), Measurable f → f =ᵐ[μW] v →
        L P ε k q v =ᵐ[μW] fun x =>
          j.foldedComponent hσ P.val f (orthantShift a z roots[P] ε k ^ q * x)) ∧
      (∑ P : Parts, T P = ContinuousLinearMap.id ℂ B) ∧
      ∀ (m : ∀ (P : Parts), (Fin r → Bool) → Dir[P] → ℕ)
        (p : ∀ P ε k, Fin (m P ε k) → ℂ), (∀ P ε k, ∑ q, ‖p P ε k q‖ ≤ M) →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ v : B,
        ‖v‖ ≤ C * ∑ P : Parts, ∑ ε : Fin r → Bool,
          (‖LpToLpRestrictCLM E ℂ ℂ μW 2 (orthantBox coords τ roots[P] ε (m P ε)) (T P v)‖ +
            ∑ k, ‖LpToLpRestrictCLM E ℂ ℂ μW 2 (orthantPos coords τ roots[P] ε)
              (residualOperator (L P ε k) (p P ε k) v)‖)

set_option maxHeartbeats 800000 in
theorem coverResidualOperators : j.CoverResidualOperatorsStatement hπ hK e := by
  classical
  intro hσ a z hca hcz haN hzN τ M
  obtain ⟨R₀, hR₀, hChamber⟩ :=
    j.coverChamberEmbedding hπ hK e hσ a z hca hcz Parts (fun P => J[P]) haN hzN τ M
  refine ⟨R₀, hR₀, fun ra rb hra hrb => ?_⟩
  let W := siegelWeight (chamberCoords hK e) ra rb τ
  let μW := mW[W]
  let B := Lp ℂ 2 μW
  have hWm : Measurable W :=
    measurable_siegelWeight (continuous_chamberCoords hK e).measurable ra rb τ
  have hWJ (J : Idx) : ∀ l ∈ cosetSubgroup F G 𝓕.i 𝓕.ν J.1, ∀ x, W (l * x) = W x :=
    fun _ hl x =>
      siegelWeight_cosetSubgroup_mul hK e 𝓕.connectedReductive 𝓕.maximalSplit 𝓕.generic ra τ rb J.2 hl x
  have hWΛ : ∀ l ∈ minimalParabolicImage F G 𝓕.i 𝓕.ν, ∀ x, W (l * x) = W x :=
    fun l hl => hWJ ⟨∅, empty_subset _⟩ l (Subgroup.mem_sup_left hl)
  have hWU (J : Idx) (w : V[J]) : ∀ x, W (w.val * x) = W x :=
    hWJ J w.val (Subgroup.mem_sup_right w.property)
  obtain ⟨Tct, _, hTae, hTinv, hTsum⟩ :=
    j.coverWeightedHarishChandraComponents hπ hσ W hWm hWΛ hWU
  let T (P : Parts) := alternatingSum Tct P.val
  have hT (P : Parts) (v : B) (f : E → ℂ) (hf : Measurable f) (hfv : f =ᵐ[μW] v) :
      T P v =ᵐ[μW] j.foldedComponent hσ P.val f :=
    alternatingSum_apply_ae Tct v _ (fun S => hTae S v f hf hfv) P.val
  have hsumT : ∑ P : Parts, T P = ContinuousLinearMap.id ℂ B := by
    rw [Finset.sum_coe_sort 𝓕.simpleRootFinset.powerset]
    exact hTsum
  let b (P : Parts) (ε : Fin r → Bool) (k : Dir[P]) := orthantShift a z roots[P] ε k
  have hb (P : Parts) (ε : Fin r → Bool) (k : Dir[P]) :
      𝓕.IsLeviNormalizingPoint J[P].1 (π (b P ε k)) := by
    rcases k with β | l
    · exact (haN P β.1 β.2).1
    · simp only [b, orthantShift, Sum.elim_inr]
      split_ifs
      · exact (hzN P l).1
      · rw [map_inv]
        exact (hzN P l).1.inv
  have hcmp (P : Parts) (ε : Fin r → Bool) (k : Dir[P]) :
      ∃ κ : ℝ≥0∞, κ ≠ ∞ ∧ ∀ x, W x ≤ κ * W (π (b P ε k) * x) := by
    obtain ⟨κ, hκ, hcomp⟩ := exists_siegelWeight_le_orthantShift coords a z hca hcz ra rb τ roots[P] ε k
    refine ⟨κ, hκ, fun x => ?_⟩
    obtain ⟨y, rfl⟩ := hπ.surjective x
    rw [← map_mul]
    exact hcomp y
  choose κ hκtop hκ using hcmp
  have htranslated (P : Parts) (ε : Fin r → Bool) (k : Dir[P]) :
      ∃ L : ℕ → B →L[ℂ] B, ∀ q (v : B) (f : E → ℂ), Measurable f → f =ᵐ[μW] v →
        L q v =ᵐ[μW] fun x => j.foldedComponent hσ P.val f (b P ε k ^ q * x) :=
    j.exists_translatedComponent_pow hπ hσ W hWm hWΛ hWU P.val
      (b P ε k) (hb P ε k) (hκtop P ε k) (hκ P ε k)
  choose L hL using htranslated
  refine ⟨T, L, hT, hL, hsumT, fun m p hp => ?_⟩
  obtain ⟨C, hC, hbound⟩ := hChamber ra rb hra hrb m p hp
  refine ⟨C, hC, fun v => ?_⟩
  have hm := Lp.aestronglyMeasurable v
  let f := hm.mk v
  have hf : Measurable f := hm.stronglyMeasurable_mk.measurable
  have hfv : f =ᵐ[μW] v := hm.ae_eq_mk.symm
  let φ (P : Parts) := j.foldedComponent hσ P.val f
  have hφT (P : Parts) : φ P =ᵐ[μW] T P v := (hT P v f hf hfv).symm
  have hφm (P : Parts) : Measurable (φ P) := by
    have h := Finset.measurable_sum P.val.powerset
      (f := fun S => ((-1 : ℂ) ^ (P.val \ S).card) • j.foldedConstantTerm hσ S f)
      fun S _ => (j.measurable_foldedConstantTerm hπ hσ S hf).const_smul _
    convert h using 1
    funext x
    simp [φ, foldedComponent, alternatingSum, Finset.sum_apply]
  have hφinv (P : Parts) : ∀ h ∈ j.coverCosetSubgroup J[P], ∀ x, φ P (h * x) = φ P x := by
    obtain ⟨hΛ, hU⟩ := j.foldedComponent_invariant hπ hσ P.val f (fun S => hTinv S f)
    exact invariant_sup _ _ _ hΛ hU
  have hsum := ae_sum_of_components T hsumT v hfv φ hφT
  let box P ε := orthantBox coords τ roots[P] ε (m P ε)
  let pos P ε := orthantPos coords τ roots[P] ε
  let rOp P ε k := residualOperator (L P ε k) (p P ε k) v
  let rFun P ε k := coverResidualFun (b P ε k) (p P ε k) (φ P)
  have hr (P : Parts) (ε : Fin r → Bool) (k : Dir[P]) : rOp P ε k =ᵐ[μW] rFun P ε k :=
    coverResidualOperator_ae (L P ε k) (b P ε k) (φ P) v (fun q => hL P ε k q v f hf hfv) (p P ε k)
  have hbox (P : Parts) ε : MemLp (φ P) 2 (μW.restrict (box P ε)) :=
    ((Lp.memLp (T P v)).ae_eq (hφT P).symm).restrict _
  have hres (P : Parts) ε k : MemLp (rFun P ε k) 2 (μW.restrict (pos P ε)) :=
    ((Lp.memLp (rOp P ε k)).ae_eq (hr P ε k)).restrict _
  obtain ⟨_, hle⟩ := hbound f φ hf hφm hφinv hsum hbox hres
  exact norm_le_of_ae_bound v hfv φ (fun P => T P v) hφT box pos rOp rFun hr hle

end CoverStandardRadicalLifts

end Langlands.Covering.CentralCover
