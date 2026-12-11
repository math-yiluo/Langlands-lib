import Langlands.Representation.Archimedean.OpenNilpotentDistributionInjectivity
import Langlands.Representation.Archimedean.RealAdjointCentralizerPolynomialDescent
import Langlands.Representation.Archimedean.RealNilpotentSliceChart

/-! # Nilpotent polynomial injectivity for a real reductive Lie algebra -/

noncomputable section

open Filter LieAlgebra Module Polynomial Set TopologicalSpace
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

/-- Distributions invariant under the adjoint fields and vanishing off the
adjoint-nilpotent set of bounded rank. -/
def realAdjointInvariantRankDistributionsOn (A : Opens L) (r : ℕ) : Submodule ℂ 𝓓'(A, ℂ) :=
  (⨅ z : L, LinearMap.ker (linearFieldDistributionAction (Ω := A) (continuousRealLieAdjoint z))) ⊓
    distributionVanishingSubmodule (RankSet r)ᶜ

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
local notation "xᴰ" x => derivedPart (K := ℝ) (x : L)

private theorem derivedEuler_adjointInvariant {D : Distr} (hD : AdjInv D) : AdjInv (T D) := by
  apply adjInv_apply_of_commute T _ hD
  intro z
  apply commute_linearFieldDistributionAction
  have h (u : L) : continuousRealLieAdjoint z u =
      ((LieAlgebra.ad ℝ S (xᴰ z) (xᴰ u) : S) : L) :=
    LinearMap.congr_fun (ad_eq_comp_derivedPart (K := ℝ) z) u
  apply ContinuousLinearMap.ext
  intro u
  change (xᴰ (continuousRealLieAdjoint z u) : L) = continuousRealLieAdjoint z (xᴰ u : L)
  rw [h u, h (xᴰ u : L), derivedPart_coe, derivedPart_coe]

section Chart

variable {x : L} {d : ℕ} (b : Fin d → L)
  (D : NilpotentNormalEulerData (derivedPart (K := ℝ) x))

local notation "O" => (Fin d → ℝ)
local notation "W" => D.normal
local notation "Coord" => (((Fin d → ℝ) × LieSubmodule.toSubmodule (LieAlgebra.center ℝ L)) × D.normal)
local notation "dilation" => LinearMap.toContinuousLinearMap D.dilation
local notation "dilationTrace" => LinearMap.trace ℝ D.normal D.dilation

variable {e : OpenPartialHomeomorph
      (((Fin d → ℝ) × LieSubmodule.toSubmodule (LieAlgebra.center ℝ L)) × D.normal) L}
    (he : ContDiffOn ℝ ∞ e e.source) (hi : ContDiffOn ℝ ∞ e.symm e.target)
    (heq : EqOn e (realNilpotentSlice b x D.normal) e.source)
    (J : (((Fin d → ℝ) × LieSubmodule.toSubmodule (LieAlgebra.center ℝ L)) × D.normal) ≃L[ℝ] L)
    {U : Opens ((Fin d → ℝ) × LieSubmodule.toSubmodule (LieAlgebra.center ℝ L))} {V : Opens D.normal}
    (hUV : productTestDomain U V ≤ chartSource e) (hA : e.target ⊆ (A : Set L))

local notation "Ω" => productTestDomain U V
local notation "Pull" => jacobianNormalizedOpenChartDistribution he hi J hUV hA
local notation "Ntest" => shiftedNormalEulerTest (U := U) (V := V)
  (LinearMap.toContinuousLinearMap D.dilation) (LinearMap.trace ℝ D.normal D.dilation)

include heq in
set_option maxHeartbeats 850000 in
private theorem normalizedOpenChart_realLieDerivedEuler (Q : Distr) (hQ : AdjInv Q)
    (f : 𝓓(Ω, ℝ)) : Pull (T Q) f = Pull Q (Ntest f) := by
  let E := realLieDerivedEulerField (L := L)
  let C := chartVectorField e E
  let N := ContinuousLinearMap.prodMap (0 : (O × Z) →L[ℝ] (O × Z)) dilation
  let c := Module.finBasis ℝ L
  let M (p : Coord) := (1 / 2 : ℝ) • adjointParameterProduct b p.1.1 (D.cartan : L)
  let Y (i : Fin (finrank ℝ L)) := chartVectorField e (continuousRealLieAdjoint (c i))
  let β (i : Fin (finrank ℝ L)) (p : Coord) := c.coord i (M p)
  let hC : ContDiffOn ℝ ∞ C Ω := (contDiffOn_chartVectorField he hi E.contDiff.contDiffOn).mono hUV
  let hN : ContDiffOn ℝ ∞ N Ω := N.contDiff.contDiffOn
  have hY (i : Fin (finrank ℝ L)) : ContDiffOn ℝ ∞ (Y i) Ω :=
    (contDiffOn_chartVectorField he hi (continuousRealLieAdjoint (c i)).contDiff.contDiffOn).mono hUV
  have hM : ContDiff ℝ ∞ M := contDiff_const.smul
    (((contDiff_adjointParameterProduct b).comp (contDiff_fst.comp contDiff_fst)).clm_apply contDiff_const)
  have hβ (i : Fin (finrank ℝ L)) : ContDiffOn ℝ ∞ (β i) Ω :=
    ((c.coord i).toContinuousLinearMap.contDiff.comp hM).contDiffOn
  have hsum : ∀ p ∈ Ω, (C - N) p = ∑ i, β i p • Y i p := by
    intro p hp
    let K := fderiv ℝ e.symm (e p)
    let F := (ContinuousLinearMap.apply ℝ L (e p)).comp continuousRealLieAdjoint
    have hl : (e : Coord → L) =ᶠ[𝓝 p] realNilpotentSlice b x W :=
      Filter.mem_of_superset (e.open_source.mem_nhds (hUV hp)) heq
    have hn := fderiv_realNilpotentSlice_normalEuler b D p
    change fderiv ℝ (realNilpotentSlice b x W) p (N p) =
      E (realNilpotentSlice b x W p) - ⁅M p, realNilpotentSlice b x W p⁆ at hn
    rw [← hl.fderiv_eq, ← heq (hUV hp)] at hn
    have h₀ := fderiv_chart_symm_apply_fderiv he hi (hUV hp) (N p)
    have h : K (E (e p) - ⁅M p, e p⁆) = N p :=
      (congrArg K hn).symm.trans h₀
    rw [map_sub] at h
    change C p - K (F (M p)) = N p at h
    have hc : ∑ i, β i p • c i = M p := c.sum_repr (M p)
    change C p - N p = _
    have hCN : C p - N p = K (F (M p)) :=
      sub_eq_iff_eq_add.mpr ((sub_eq_iff_eq_add.mp h).trans (add_comm _ _))
    rw [hCN, ← hc, map_sum, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, map_smul]; rfl
  have hz (i : Fin (finrank ℝ L)) (g : 𝓓(Ω, ℝ)) :
      Pull Q (vectorFieldDivergenceTest (hY i) g) = 0 := by
    have h := DFunLike.congr_fun
      (jacobianNormalizedOpenChartDistribution_comp_vectorFieldDivergenceTest he hi J
        hUV hA Q (continuousRealLieAdjoint (c i)).contDiff) g
    change Pull Q (vectorFieldDivergenceTest (hY i) g) = Pull (X[c i] Q) g at h
    rw [show X[c i] Q = 0 from hQ (c i)] at h
    exact h
  have hCN := eval_vectorFieldDivergenceTest_eq_zero_of_weighted hY hβ (hC.sub hN) hsum (Pull Q) hz f
  rw [vectorFieldDivergenceTest_sub hC hN, sub_apply, map_sub, sub_eq_zero] at hCN
  have htransport := DFunLike.congr_fun
    (jacobianNormalizedOpenChartDistribution_comp_vectorFieldDivergenceTest he hi J hUV hA Q E.contDiff) f
  change Pull Q (vectorFieldDivergenceTest hC f) = Pull (T Q) f at htransport
  have hNtest : vectorFieldDivergenceTest hN f = Ntest f := by
    have hlin : N.toLinearMap = LinearMap.prodMap (0 : End ℝ (O × Z)) D.dilation := rfl
    apply DFunLike.ext
    intro p
    rw [vectorFieldDivergenceTest_apply, shiftedNormalEulerTest_apply]
    change -(fderiv ℝ f p (0, dilation p.2) + f p * vectorFieldDivergence N p) =
      -fderiv ℝ f p (0, dilation p.2) - dilationTrace * f p
    rw [vectorFieldDivergence_linear, hlin, LinearMap.trace_prodMap', map_zero, zero_add]
    ring
  rw [← hNtest, ← hCN, htransport]

include heq in
set_option maxHeartbeats 850000 in
private theorem normalizedOpenChart_aeval_realLieDerivedEuler (Q : Distr) (hQ : AdjInv Q)
    (q : ℝ[X]) (f : 𝓓(Ω, ℝ)) :
    Pull (aeval (LinearMap.restrictScalars ℝ T) q Q) f = Pull Q (aeval Ntest q f) := by
  let E := LinearMap.restrictScalars ℝ T
  have hp (n : ℕ) (Q' : Distr) (hQ' : AdjInv Q') (g : 𝓓(Ω, ℝ)) :
      Pull ((E ^ n) Q') g = Pull Q' ((Ntest ^ n) g) := by
    induction n generalizing Q' with
    | zero => simp only [pow_zero, Module.End.one_apply]
    | succ n ih =>
      rw [pow_succ E, Module.End.mul_apply]
      change Pull ((E ^ n) (T Q')) g = _
      rw [ih _ (derivedEuler_adjointInvariant hQ'), pow_succ' Ntest, Module.End.mul_apply]
      exact normalizedOpenChart_realLieDerivedEuler b D he hi heq J hUV hA Q' hQ' _
  let R : Distr →ₗ[ℝ] 𝓓'(Ω, ℂ) :=
    { toFun := Pull
      map_add' := fun _ _ ↦ by apply DFunLike.ext; intro g; rfl
      map_smul' := fun _ _ ↦ by apply DFunLike.ext; intro g; rfl }
  change R (aeval E q Q) f = (R Q) (aeval Ntest q f)
  rw [aeval_eq_sum_range, aeval_eq_sum_range]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, sum_apply, smul_apply]
  exact Finset.sum_congr rfl fun n _ ↦ congrArg (q.coeff n • ·) (hp n Q hQ f)

end Chart

set_option maxHeartbeats 850000 in
/-- A fixed neighborhood of an adjoint-nilpotent point supports the local
Euler annihilator calculation for distributions of bounded nilpotent rank. -/
theorem exists_local_realLieDerivedEulerAnnihilation [Nontrivial S]
    [LieAlgebra.IsKilling ℝ S] {x : L}
    (hx : IsNilpotent (LieAlgebra.ad ℝ L x)) (hxA : x ∈ A) :
    ∃ B : Opens L, x ∈ B ∧ B ≤ A ∧
      ∀ Q : Distr, AdjInv Q →
        Distribution.IsVanishingOn Q (RankSet (finrank ℝ (LieAlgebra.ad ℝ L x).range))ᶜ →
        ∃ q : ℝ[X], q.Monic ∧
          (∀ z : ℂ, q.eval₂ Complex.ofRealHom z = 0 → z.re < -(finrank ℝ S : ℝ) / 2) ∧
          Distribution.IsVanishingOn (aeval (LinearMap.restrictScalars ℝ T) q Q) B := by
  have hxD := (isNilpotent_ad_iff_derivedPart (K := ℝ) x).mp hx
  obtain ⟨D⟩ := nilpotentNormalEulerData_nonempty (xᴰ x) hxD
  obtain ⟨d, b, e, J, h0, hA, heq, he, hi⟩ := exists_realNilpotentSlice_chart D A.isOpen hxA
  let O := Fin d → ℝ
  let W := D.normal
  have hRank := eventually_realNilpotentSlice_mem_rankSet_iff b D hx
  obtain ⟨u, v, hu, h0u, hv, h0v, huv⟩ := mem_nhds_prod_iff'.mp
    (inter_mem (e.open_source.mem_nhds h0) hRank)
  let U₁ : Opens (O × Z) := ⟨u, hu⟩
  let V₁ : Opens W := ⟨v, hv⟩
  have hUV₁ : productTestDomain U₁ V₁ ≤ chartSource e := huv.trans inter_subset_left
  obtain ⟨U, V, K, hp, hK₀, hK⟩ := exists_productTestDomain_subset_compact
    (p := (0 : (O × Z) × W)) (show (0 : (O × Z) × W) ∈ productTestDomain U₁ V₁ from ⟨h0u, h0v⟩)
  have hsmall : productTestDomain U V ≤ productTestDomain U₁ V₁ := hK₀.trans hK
  have hsub : productTestDomain U V ≤ chartSource e := hsmall.trans hUV₁
  let B : Opens L := ⟨e '' (productTestDomain U V : Set ((O × Z) × W)),
    (e.isOpen_image_iff_of_subset_source hsub).mpr (productTestDomain U V).isOpen⟩
  have hBA : B ≤ A := by
    rintro y ⟨p, hp', rfl⟩
    exact hA (e.map_source (hsub hp'))
  have he0 : e 0 = x := (heq h0).trans (realNilpotentSlice_zero b x W)
  refine ⟨B, ⟨0, hp, he0⟩, hBA, ?_⟩
  intro Q hQ hsupport
  let P := jacobianNormalizedOpenChartDistribution he hi J hUV₁ hA Q
  have hP : Distribution.IsVanishingOn P {p : (O × Z) × W | p.2 ≠ 0} := by
    apply isVanishingOn_jacobianNormalizedOpenChartDistribution he hi J hUV₁ hA Q hsupport
    rintro y ⟨p, hp', rfl⟩
    exact fun hy ↦ hp'.1 ((huv hp'.2).2.mp ((heq (hUV₁ hp'.2)) ▸ hy))
  let C := LinearMap.toContinuousLinearMap D.dilation
  let a := LinearMap.trace ℝ W D.dilation
  have hc (i : Fin (finrank ℝ W)) : C (D.basis i) = D.weight i • D.basis i := D.dilation_basis_eq i
  let n := smoothDistributionCompactOrder P hK + 1
  let q := normalEulerPolynomial D.weight a n
  refine ⟨q, normalEulerPolynomial_monic _ _ _, ?_, ?_⟩
  · intro z hz
    have h := normalEulerPolynomial_root_real_le D.weight a n (fun i ↦ (D.weight_pos i).le) hz
    have hb : (finrank ℝ S : ℝ) / 2 < a := D.half_finrank_lt_trace_dilation hxD
    linarith [h.2]
  · apply isVanishingOn_image_of_jacobianNormalizedOpenChartDistribution_eq_zero he hi J hsub hA
    rw [← jacobianNormalizedOpenChartDistribution_mono he hi J hUV₁ hA hsmall]
    apply DFunLike.ext
    intro f
    let g : 𝓓(productTestDomain U₁ V₁, ℝ) := TestFunction.monoCLM ℝ f
    have hg : (g : (O × Z) × W → ℝ) = f := by
      dsimp only [g]
      rw [TestFunction.monoCLM_apply, ite_eq_left ⟨le_rfl, hsmall⟩]
    have hgK : tsupport g ⊆ K := by rw [hg]; exact f.tsupport_subset.trans hK₀
    change jacobianNormalizedOpenChartDistribution he hi J hUV₁ hA
      (aeval (LinearMap.restrictScalars ℝ T) q Q) g = 0
    rw [normalizedOpenChart_aeval_realLieDerivedEuler b D he hi heq J hUV₁ hA Q hQ]
    exact eval_aeval_normalEulerPolynomial_eq_zero C a D.basis D.weight hc P hP hK g hgK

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

set_option maxHeartbeats 900000 in
/-- An adjoint-invariant distribution supported inside the nilpotent locus
in an open domain of a reductive algebra with nonzero derived ideal is zero
if a nonzero polynomial in its invariant quadratic action annihilates it. -/
theorem realNilpotentDistribution_eq_zero_of_invariantQuadraticPolynomial
    [Nontrivial S] [LieAlgebra.IsKilling ℝ S]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : LinearMap.BilinForm ℝ L) (hB : B.Nondegenerate) (hBS : B.IsSymm)
    (hBI : B.lieInvariant L) (b : Basis ι ℝ L) (D : Distr) (hD : AdjInv D)
    (hN : ∀ x ∈ Distribution.dsupport D ∩ (A : Set L), IsNilpotent (LieAlgebra.ad ℝ L x))
    {p : ℂ[X]} (hp : p ≠ 0) (hPoly : IsBilinFormLaplacianPolynomialAnnihilator B hB b D p) :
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
    obtain ⟨R, F, C, hsplit, hrf, hhr, hhf, hc, hcomm, hvan⟩ :=
      exists_reductiveQuadraticDistributionSplit (A := A) B hB hBS hBI b
    have hpres (Q : End ℂ Distr) (hQI : ∀ z, Commute Q X[z])
        (hQV : ∀ (d : Distr) (s : Set L), Distribution.IsVanishingOn d s →
          Distribution.IsVanishingOn (Q d) s) :
        Q ∈ submodulePairStabilizer U N := by
      refine (mem_submodulePairStabilizer_iff U N Q).mpr ⟨?_, fun d hd ↦ hQV d _ hd⟩
      intro d hd
      have hm := (mem_realAdjointInvariantRankDistributionsOn d _).mp hd
      exact (mem_realAdjointInvariantRankDistributionsOn _ _).mpr
        ⟨adjInv_apply_of_commute Q hQI hm.1, hQV d _ hm.2⟩
    let r : submodulePairStabilizer U N := ⟨R, hpres R (fun z ↦ (hcomm z).1)
      (fun d s h ↦ (hvan d s h).1)⟩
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
    have hinj := injective_aeval_subquotient_lowering_add t r f c a
      (Subtype.ext hrf) (Subtype.ext hhr) (Subtype.ext hhf) htc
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
          linarith) hp
    let d : U := ⟨D, (mem_realAdjointInvariantRankDistributionsOn _ _).mpr ⟨hD, hV⟩⟩
    have hzero : aeval (subquotientEndomorphism U N (f + c)) p ((N.comap U.subtype).mkQ d) = 0 :=
      (subquotientEndomorphism_aeval_mkQ_eq_zero_iff U N (f + c) p d).mpr (by
        change aeval (F + C) p D ∈ N
        rw [← hsplit, show aeval (bilinFormLaplacianDistributionAction B hB b) p D = 0 from hPoly]
        exact N.zero_mem)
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

end Langlands.Archimedean
