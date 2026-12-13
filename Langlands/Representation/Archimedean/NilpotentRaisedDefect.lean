import Langlands.Representation.Archimedean.RealNilpotentDistributionInjectivity
import Langlands.Representation.Archimedean.DerivedQuadraticLevel
import Langlands.Algebra.RaisingLoweringInjective

/-! # Injectivity of the raised quadratic defect on the nilpotent set -/

noncomputable section

open Filter LieAlgebra Module MeasureTheory Polynomial Set TopologicalSpace
open scoped ContDiff Distributions Topology
open Langlands.Algebra Langlands.Geometry.Manifold Langlands.HarmonicAnalysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Archimedean

attribute [local instance] LieRing.ofAssociativeRing
attribute [local instance 50] realLieAlgebraNorm realLieAlgebraNormedSpace

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
  {A : Opens L}

local notation "Z" => LieSubmodule.toSubmodule (LieAlgebra.center ℝ L)
local notation "S" => derivedSeries ℝ L 1
local notation "RankSet" => adjointNilpotentRankSet (L := L)
local notation "Distr" => 𝓓'(A, ℂ)
local notation "AdjInv" => IsInvariantUnderLinearFields (A := A) continuousRealLieAdjoint
local notation "X[" z "]" => linearFieldDistributionAction (Ω := A) (continuousRealLieAdjoint z)

private theorem mem_realAdjointInvariantRankDistributionsOn (D : Distr) (r : ℕ) :
    D ∈ realAdjointInvariantRankDistributionsOn A r ↔
      AdjInv D ∧ Distribution.IsVanishingOn D (RankSet r)ᶜ := by
  simp only [realAdjointInvariantRankDistributionsOn, Submodule.mem_inf, Submodule.mem_iInf,
    LinearMap.mem_ker]
  rfl

private theorem adjInv_apply_of_commute (Q : End ℂ Distr) (hQ : ∀ z, Commute Q X[z])
    {D : Distr} (hD : AdjInv D) : AdjInv (Q D) := by
  intro z
  change X[z] (Q D) = 0
  have hz : X[z] D = 0 := hD z
  have h : Q (X[z] D) = X[z] (Q D) := LinearMap.congr_fun (hQ z).eq D
  rw [← h, hz, map_zero]

variable [LieAlgebra.IsKilling ℝ (L ⧸ LieAlgebra.center ℝ L)]

local notation "T" => linearFieldDistributionAction (Ω := A) realLieDerivedEulerField
omit [LieAlgebra.IsKilling ℝ (L ⧸ LieAlgebra.center ℝ L)] in
private theorem restrictScalars_aeval_ofReal (Q : End ℂ Distr) (p : ℝ[X]) (D : Distr) :
    aeval Q (p.map Complex.ofRealHom) D = aeval (Q.restrictScalars ℝ) p D := by
  let ρ : End ℂ Distr →ₐ[ℝ] End ℝ Distr :=
    { toFun := LinearMap.restrictScalars ℝ
      map_one' := rfl
      map_mul' _ _ := rfl
      map_zero' := rfl
      map_add' _ _ := rfl
      commutes' _ := rfl }
  rw [show Q.restrictScalars ℝ = ρ Q from rfl, aeval_algHom_apply ρ Q p]
  change aeval Q (p.map Complex.ofRealHom) D = (aeval Q p) D
  rw [aeval_eq_aeval_map (IsScalarTower.algebraMap_eq ℝ ℂ (End ℂ Distr)).symm]
  rfl


local notation "P" => realLieDerivedEulerField (L := L)

/-- The eigen-equation defect followed by the raising operator of the derived ideal. -/
def raisedQuadraticDefect {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : LinearMap.BilinForm ℝ L) (hB : B.Nondegenerate) (b : Basis ι ℝ L) (z : ℂ) :
    End ℂ Distr :=
  quadraticLevelRaising B P * (bilinFormLaplacianDistributionAction B hB b - z • 1)

set_option maxHeartbeats 1300000 in
/-- A distribution supported on the adjoint nilpotent set and invariant under the adjoint
fields vanishes if its quadratic eigen-equation defect is killed by the raising operator. -/
theorem realNilpotentDistribution_eq_zero_of_raisedQuadraticDefect
    [Nontrivial S] [LieAlgebra.IsKilling ℝ S]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : LinearMap.BilinForm ℝ L) (hB : B.Nondegenerate) (hBS : B.IsSymm)
    (hBI : B.lieInvariant L) (b : Basis ι ℝ L) (D : Distr) (hD : AdjInv D)
    (hN : ∀ x ∈ Distribution.dsupport D ∩ (A : Set L), IsNilpotent (LieAlgebra.ad ℝ L x))
    (z : ℂ) (hdef : raisedQuadraticDefect B hB b z D = 0) :
    D = 0 := by
  let K := Distribution.dsupport D ∩ (A : Set L)
  have hK : K = ∅ := by
    by_contra hn
    let rank (x : L) := finrank ℝ (LieAlgebra.ad ℝ L x).range
    have hfin : (rank '' K).Finite := by
      apply (Set.finite_Iic (finrank ℝ L)).subset
      rintro _ ⟨y, _, rfl⟩
      exact (LieAlgebra.ad ℝ L y).finrank_range_le
    obtain ⟨x, hx, hmax⟩ := Set.Finite.exists_maximalFor' rank K hfin
      (Set.nonempty_iff_ne_empty.mpr hn)
    have hsub : K ⊆ RankSet (rank x) := fun y hy ↦
      ⟨hN y hy, (le_total (rank y) (rank x)).elim id (hmax hy)⟩
    have hV : Distribution.IsVanishingOn D (RankSet (rank x))ᶜ := by
      intro f hf
      apply smoothDistribution_isVanishingOn_compl_dsupport D
      intro y hy hyD
      exact hf hy (hsub ⟨hyD, f.tsupport_subset hy⟩)
    obtain ⟨V, hxV, _, hann⟩ := exists_local_realLieDerivedEulerAnnihilation (L := L) (hN x hx) hx.2
    let U := realAdjointInvariantRankDistributionsOn A (rank x)
    let N := distributionVanishingSubmodule (Ω := A) (V : Set L)
    let a : ℂ := (((finrank ℝ S : ℝ) / 2) : ℝ)
    let R := quadraticLevelRaising (Ω := A) B P
    obtain ⟨_, F, C, hsplit, _, _, hhf, hc, hcomm, hvan⟩ :=
      exists_reductiveQuadraticDistributionSplit (A := A) B hB hBS hBI b
    have hP := symm_realLieDerivedEulerField B hBS hBI
    have hPP := realLieDerivedEulerField_idempotent (L := L)
    have hhr : ⁅T + a • 1, R⁆ = 2 • R := by
      have h := shiftedEuler_lie_quadraticLevelRaising (Ω := A) B P hP hPP
      rw [trace_realLieDerivedEulerField] at h
      exact h
    have hrf : ⁅R, F⁆ = T + a • 1 := by
      apply lie_lowering_of_lie_sum _ _ _ C _ hhr hhf (hc.add_left ((Commute.one_left C).smul_left a))
      rw [← hsplit]
      have h := quadraticLevelRaising_lie_laplacian (Ω := A) B P hP hPP hB hBS b
      rw [trace_realLieDerivedEulerField] at h
      exact h
    have hpres (Q : End ℂ Distr) (hQI : ∀ z, Commute Q X[z])
        (hQV : ∀ (d : Distr) (s : Set L), Distribution.IsVanishingOn d s →
          Distribution.IsVanishingOn (Q d) s) :
        Q ∈ submodulePairStabilizer U N := by
      refine (mem_submodulePairStabilizer_iff U N Q).mpr ⟨?_, fun d hd ↦ hQV d _ hd⟩
      intro d hd
      have hm := (mem_realAdjointInvariantRankDistributionsOn d _).mp hd
      exact (mem_realAdjointInvariantRankDistributionsOn _ _).mpr
        ⟨adjInv_apply_of_commute Q hQI hm.1, hQV d _ hm.2⟩
    let r : submodulePairStabilizer U N := ⟨R, hpres R (commute_quadraticLevelRaising_adjoint B hBS hBI)
      (fun _ _ h => isVanishingOn_quadraticLevelRaising B P h)⟩
    let f : submodulePairStabilizer U N := ⟨F, hpres F (fun z ↦ (hcomm z).2.1)
      (fun d s h ↦ (hvan d s h).2.1)⟩
    let t : submodulePairStabilizer U N := ⟨T, hpres T (fun z ↦ (hcomm z).2.2.1)
      (fun d s h ↦ (hvan d s h).2.2.1)⟩
    let c : submodulePairStabilizer U N := ⟨C, hpres C (fun z ↦ (hcomm z).2.2.2)
      (fun d s h ↦ (hvan d s h).2.2.2)⟩
    have htc : Commute (t + a • 1) c := by
      apply Subtype.ext
      change Commute (T + a • 1) C
      exact hc.add_left ((Commute.one_left C).smul_left a)
    have htc' : Commute (t + a • 1) (c - z • 1) :=
      htc.sub_right ((Commute.one_right _).smul_right z)
    have hinj := injective_subquotient_raisingAfterLowering_add t r f (c - z • 1) a
      (Subtype.ext hrf) (Subtype.ext hhr) (Subtype.ext hhf) htc'
      (fun d hd ↦ by
        have hm := (mem_realAdjointInvariantRankDistributionsOn d _).mp hd
        obtain ⟨q, hq, hroot, hqd⟩ := hann d hm.1 hm.2
        refine ⟨q.map Complex.ofRealHom, hq.map _, ?_, ?_⟩
        · change Distribution.IsVanishingOn (aeval T (q.map Complex.ofRealHom) d) V
          rw [restrictScalars_aeval_ofReal]
          exact hqd
        · intro z hz
          rw [eval_map] at hz
          have hlt := hroot z hz
          simp only [Complex.add_re, a, Complex.ofReal_re]
          linarith)
    let d : U := ⟨D, (mem_realAdjointInvariantRankDistributionsOn _ _).mpr ⟨hD, hV⟩⟩
    have hzero : subquotientEndomorphism U N (r * (f + (c - z • 1))) ((N.comap U.subtype).mkQ d) = 0 := by
      rw [subquotientEndomorphism_mkQ, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      change (R * (F + (C - z • 1))) D ∈ N
      rw [← add_sub_assoc, ← hsplit]
      exact (show raisedQuadraticDefect B hB b z D ∈ N by rw [hdef]; exact N.zero_mem)
    have hv : Distribution.IsVanishingOn D V :=
      (Submodule.Quotient.mk_eq_zero (N.comap U.subtype)).mp (hinj (hzero.trans (map_zero _).symm))
    exact Set.disjoint_left.mp (hv.disjoint_dsupport V.isOpen) hxV hx.1
  apply DFunLike.ext
  intro f
  change D f = 0
  apply smoothDistribution_isVanishingOn_compl_dsupport D
  intro y hy hyD
  have hyK : y ∈ K := ⟨hyD, f.tsupport_subset hy⟩
  rw [hK] at hyK
  exact hyK

set_option maxHeartbeats 850000 in
/-- Agreement of an invariant quadratic eigendistribution with an invariant locally
integrable density off the adjoint nilpotent set implies equality on the whole domain. -/
theorem eq_ofFun_of_dsupport_sub_nilpotent
    [Nontrivial S] [LieAlgebra.IsKilling ℝ S]
    [MeasurableSpace L] [BorelSpace L] {μ : Measure L} [μ.IsAddHaarMeasure]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : LinearMap.BilinForm ℝ L) (hB : B.Nondegenerate) (hBS : B.IsSymm)
    (hBI : B.lieInvariant L) (b : Basis ι ℝ L) (D : Distr) (hD : AdjInv D)
    (z : ℂ) (heig : bilinFormLaplacianDistributionAction B hB b D = z • D)
    {v : L → ℂ} (hv : LocallyIntegrableOn v A μ)
    (hinv : AdjInv (Distribution.ofFun A v μ ⊤))
    (hN : ∀ x ∈ Distribution.dsupport (D - Distribution.ofFun A v μ ⊤) ∩ (A : Set L),
      IsNilpotent (LieAlgebra.ad ℝ L x)) : D = Distribution.ofFun A v μ ⊤ := by
  let W := Distribution.ofFun A v μ ⊤
  let U := D - W
  let Q := bilinFormLaplacianDistributionAction (Ω := A) B hB b
  have hU : AdjInv U := by
    intro x
    change X[x] (D - W) = 0
    rw [map_sub, show X[x] D = 0 from hD x, show X[x] W = 0 from hinv x, sub_zero]
  have he : Q W - z • W = z • U - Q U := by
    unfold U
    rw [map_sub, smul_sub, show Q D = z • D from heig]
    abel
  have hvan : Distribution.IsVanishingOn U {x | derivedQuadraticLevel B x ≠ 0} := by
    intro f hf
    apply smoothDistribution_isVanishingOn_compl_dsupport U
    intro x hx hxD
    exact hf hx (derivedQuadraticLevel_eq_zero_of_nilpotent B hBS hBI
      (hN x ⟨hxD, f.tsupport_subset hx⟩))
  have hdef : Distribution.IsVanishingOn (Q W - z • W) {x | derivedQuadraticLevel B x ≠ 0} := by
    obtain ⟨_, F, C, hsplit, _, _, _, _, _, hpres⟩ :=
      exists_reductiveQuadraticDistributionSplit (A := A) B hB hBS hBI b
    rw [he, show Q = F + C from hsplit]
    intro f hf
    change z • U f - (F U f + C U f) = 0
    rw [hvan f hf, (hpres U _ hvan).2.1 f hf, (hpres U _ hvan).2.2.2 f hf, smul_zero,
      add_zero, sub_zero]
  have hr : quadraticLevelRaising B P (Q W - z • W) = 0 :=
    quadraticLevelRaising_laplacian_defect_eq_zero B P (symm_realLieDerivedEulerField B hBS hBI)
      realLieDerivedEulerField_idempotent hB hBS b hv (ae_derivedQuadraticLevel_ne_zero B hBS hBI hB μ)
      z hdef
  apply sub_eq_zero.mp
  apply realNilpotentDistribution_eq_zero_of_raisedQuadraticDefect B hB hBS hBI b U hU hN z
  change quadraticLevelRaising B P (Q U - z • U) = 0
  rw [← neg_sub, ← he, map_neg, hr, neg_zero]

end Langlands.Archimedean
