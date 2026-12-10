import Langlands.Global.SimilitudeFiniteCongruenceProduct
import Langlands.Global.SimilitudeLocalGroupVolume

/-! # Finite trace compatibility of similitude Haar products -/

noncomputable section

open Filter Function MeasureTheory Module Set
open scoped BigOperators NNReal ENNReal TensorProduct

set_option autoImplicit false

namespace Langlands.Shimura.AlgebraInvolution

open Langlands.Global Langlands.Global.RationalLattice

variable {B : Type} [Ring B] [Algebra ℚ B] [Module.Finite ℚ B]

local notation "V" => FinitePlace ℚ
local notation "K" v:max => FiniteCompletion ℚ v
local notation "Bv" v:max => (K v ⊗[ℚ] B)
local notation "LieF" s:max => (FiniteAdeles ℚ ⊗[ℚ] AlgebraInvolution.lieAlgebra s)
local notation "LieV" s:max v:max =>
  AlgebraInvolution.similitudeLieAlgebra (AlgebraInvolution.baseChange s (K v))
local notation "GroupV" s:max v:max =>
  AlgebraInvolution.similitudes (AlgebraInvolution.baseChange s (K v))
local notation "G" s:max v:max Λ:max N:max =>
  SetLike.coe (AlgebraInvolution.orderCongruenceSubgroup (AlgebraInvolution.baseChange s (K v))
    (localCompletedOrder Λ v) N)
local notation "L" s:max v:max Λ:max N:max =>
  SetLike.coe (AlgebraInvolution.orderLieAddSubgroup (AlgebraInvolution.baseChange s (K v))
    (localCompletedOrder Λ v) (N : K v))

private local instance (v : V) : TopologicalSpace (Bv v) := moduleTopology (K v) _
private local instance (s : AlgebraInvolution ℚ B) (v : V) : MeasurableSpace (LieV s v) :=
  borel _
private local instance (s : AlgebraInvolution ℚ B) (v : V) :
    MeasurableSpace (GroupV s v) := borel _
attribute [local instance] finiteLieBorel finiteAdelicBorel

/-- A local order Lie lattice has the Gram mass of its rational integral basis. -/
theorem measure_localOrderLieLattice_eq_localGramVolumeFactor
    (σ : AlgebraInvolution ℚ B)
    (a : ∀ v : V, Measure (LieV σ v)) (ha : ∀ v, σ.HasLocalLieTraceNormalization v (a v))
    (Λ : Subring B) (hfg : Λ.toAddSubgroup.FG) (hspan : Submodule.span ℚ (Λ : Set B) = ⊤)
    {N : ℕ} (hN : N ≠ 0) (v : V) :
    let M := σ.congruenceLieLatticeInLie Λ N
    letI : Submodule.IsLattice ℚ M := σ.congruenceLieLatticeInLie_isLattice Λ hfg hspan hN
    let b := finBasis ℤ M
    a v (L σ v Λ N) =
      localGramVolumeFactor v (σ.lieAlgebraTraceForm.toMatrix (b.extendOfIsLattice ℚ)).det := by
  classical
  intro M b
  let : Submodule.IsLattice ℚ M := σ.congruenceLieLatticeInLie_isLattice Λ hfg hspan hN
  let D := σ.lieAlgebraTraceForm
  let d := (D.toMatrix (b.extendOfIsLattice ℚ)).det
  let : TopologicalSpace (K v ⊗[ℚ] σ.lieAlgebra) := moduleTopology (K v) _
  let : MeasurableSpace (K v ⊗[ℚ] σ.lieAlgebra) := borel _
  let : BorelSpace (K v ⊗[ℚ] σ.lieAlgebra) := ⟨rfl⟩
  let : BorelSpace (LieV σ v) := ⟨rfl⟩
  let e := σ.localLieBaseChangeEquiv v
  let μ := (a v).map e.symm
  let C := (b.extendOfIsLattice ℚ).baseChange (K v)
  have hpre : μ (localCoordinateLattice v C) = a v (L σ v Λ N) := by
    rw [(σ.preimage_localOrderLieLattice_eq v Λ hfg hspan hN b).symm]
    change (a v).map e.symm (e ⁻¹' (L σ v Λ N)) = _
    calc
      _ = a v (e.symm ⁻¹' (e ⁻¹' (L σ v Λ N))) :=
        e.symm.toHomeomorph.toMeasurableEquiv.map_apply _
      _ = _ := by
        congr 1
        ext x
        simp
  have hdet : ((D.baseChange (K v)).toMatrix C).det = algebraMap ℚ (K v) d := by
    change _ = algebraMap ℚ (K v) (D.toMatrix (b.extendOfIsLattice ℚ)).det
    rw [RingHom.map_det]
    congr 1
    ext i j
    simp [C, LinearMap.BilinForm.toMatrix_apply, Algebra.smul_def]
  rw [← hpre, (ha v).2 _ C, hdet]
  rfl

/-- In the regular trace normalization, a fixed order Lie lattice has unit mass
at almost all finite places. -/
theorem eventually_measure_localOrderLieLattice_eq_one [IsSimpleRing B]
    (σ : AlgebraInvolution ℚ B)
    (a : ∀ v : V, Measure (LieV σ v)) (ha : ∀ v, σ.HasLocalLieTraceNormalization v (a v))
    (Λ : Subring B) (hfg : Λ.toAddSubgroup.FG) (hspan : Submodule.span ℚ (Λ : Set B) = ⊤)
    {N : ℕ} (hN : N ≠ 0) : ∀ᶠ v : V in Filter.cofinite, a v (L σ v Λ N) = 1 := by
  classical
  let M := σ.congruenceLieLatticeInLie Λ N
  let : Submodule.IsLattice ℚ M := σ.congruenceLieLatticeInLie_isLattice Λ hfg hspan hN
  let b := finBasis ℤ M
  let D := σ.lieAlgebraTraceForm
  let d := (D.toMatrix (b.extendOfIsLattice ℚ)).det
  have hd : d ≠ 0 := (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero
    (b.extendOfIsLattice ℚ)).mp σ.lieAlgebraTraceForm_nondegenerate
  let norm (v : V) : ℝ := ‖algebraMap ℚ (K v) d‖
  let e : V ≃ NumberField.FinitePlace ℚ := NumberField.FinitePlace.equivHeightOneSpectrum.symm
  have hfin : (mulSupport norm).Finite :=
    (NumberField.FinitePlace.hasFiniteMulSupport hd).preimage e.injective.injOn
  have hone : ∀ᶠ v in Filter.cofinite, norm v = 1 := Filter.eventually_cofinite.mpr hfin
  filter_upwards [hone] with v hv
  rw [show a v (L σ v Λ N) = localGramVolumeFactor v d from
    σ.measure_localOrderLieLattice_eq_localGramVolumeFactor a ha Λ hfg hspan hN v]
  change ENNReal.ofReal (Real.sqrt (norm v)) = 1
  rw [hv, Real.sqrt_one, ENNReal.ofReal_one]

private theorem hasProd_completedCongruenceLieLattice [IsSimpleRing B]
    (σ : AlgebraInvolution ℚ B) (η : Measure (LieF σ)) (hη : σ.HasFiniteLieTraceNormalization η)
    (a : ∀ v : V, Measure (LieV σ v)) (ha : ∀ v, σ.HasLocalLieTraceNormalization v (a v))
    (Λ : Subring B) (hfg : Λ.toAddSubgroup.FG) (hspan : Submodule.span ℚ (Λ : Set B) = ⊤)
    {N : ℕ} (hN : N ≠ 0) :
    let m := η (completedIntegralLattice (σ.congruenceLieLatticeInLie Λ N))
    HasProd (fun v => (a v (L σ v Λ N)).toNNReal) m.toNNReal ∧ m ≠ 0 ∧ m ≠ ∞ := by
  classical
  let M := σ.congruenceLieLatticeInLie Λ N
  let : Submodule.IsLattice ℚ M := σ.congruenceLieLatticeInLie_isLattice Λ hfg hspan hN
  let b := finBasis ℤ M
  let D := σ.lieAlgebraTraceForm
  let d := (D.toMatrix (b.extendOfIsLattice ℚ)).det
  have hd : d ≠ 0 := (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero
    (b.extendOfIsLattice ℚ)).mp σ.lieAlgebraTraceForm_nondegenerate
  let f (v : V) := a v (L σ v Λ N)
  have hmass (v : V) : f v = localGramVolumeFactor v d :=
    σ.measure_localOrderLieLattice_eq_localGramVolumeFactor a ha Λ hfg hspan hN v
  have hfin : (mulSupport f).Finite := Filter.eventually_cofinite.mp
    (σ.eventually_measure_localOrderLieLattice_eq_one a ha Λ hfg hspan hN)
  let s := hfin.toFinset
  have hone (v : V) (hv : v ∉ s) : f v = 1 :=
    notMem_mulSupport.mp fun h => hv (hfin.mem_toFinset.mpr h)
  have hprod := σ.measure_completedCongruenceLieLattice_eq_finprod_local η hη a ha Λ hfg hspan hN
  change η (completedIntegralLattice M) = ∏ᶠ v, f v at hprod
  rw [finprod_eq_prod_of_mulSupport_subset f (s := s)
    (fun v hv => by_contra fun h => hv (hone v h))] at hprod
  change HasProd (fun v => (f v).toNNReal) (η (completedIntegralLattice M)).toNNReal ∧
    η (completedIntegralLattice M) ≠ 0 ∧ η (completedIntegralLattice M) ≠ ∞
  rw [hprod, ENNReal.toNNReal_prod]
  refine ⟨hasProd_prod_of_ne_finset_one (fun v hv => by simp [hone v hv]), ?_, ?_⟩
  · refine Finset.prod_ne_zero_iff.mpr fun v _ => ?_
    rw [show f v = localGramVolumeFactor v d from hmass v]
    exact (ENNReal.ofReal_pos.mpr (Real.sqrt_pos_of_pos
      (norm_pos_iff.mpr ((algebraMap ℚ (K v)).injective.ne hd)))).ne'
  · refine ENNReal.prod_ne_top fun v _ => ?_
    rw [show f v = localGramVolumeFactor v d from hmass v]
    exact ENNReal.ofReal_ne_top

variable [Nontrivial B] [IsSimpleRing B]

/-- Equality of the local cross products at a positive level gives equality of the
finite adelic ratios. Both local additive families and both finite adelic additive
measures have regular-trace normalization, and the two group products have common
convergence factors and residue. -/
theorem finiteCongruenceLieVolumeRatio_eq_of_local (σ τ : AlgebraInvolution ℚ B)
    {Λ : Subring B} (hfg : Λ.toAddSubgroup.FG) (hspan : Submodule.span ℚ (Λ : Set B) = ⊤)
    {μ : Measure σ.FiniteAdelicPoints} {ν : Measure τ.FiniteAdelicPoints}
    {η : Measure (LieF σ)} {θ : Measure (LieF τ)}
    (hη : σ.HasFiniteLieTraceNormalization η) (hθ : τ.HasFiniteLieTraceNormalization θ)
    {g : ∀ v : V, Measure (GroupV σ v)} {k : ∀ v : V, Measure (GroupV τ v)}
    {a : ∀ v : V, Measure (LieV σ v)} {b : ∀ v : V, Measure (LieV τ v)}
    (ha : ∀ v, σ.HasLocalLieTraceNormalization v (a v))
    (hb : ∀ v, τ.HasLocalLieTraceNormalization v (b v))
    {factor : V → ℝ≥0} {residue : ℝ≥0}
    (hμ : σ.IsCongruenceTamagawaFiniteProduct Λ g factor residue μ)
    (hν : τ.IsCongruenceTamagawaFiniteProduct Λ k factor residue ν)
    {N : ℕ} (hN : N ≠ 0)
    (hlocal : ∀ v : V, g v (G σ v Λ N) * b v (L τ v Λ N) =
      k v (G τ v Λ N) * a v (L σ v Λ N)) :
    σ.finiteCongruenceLieVolumeRatio μ η Λ N = τ.finiteCongruenceLieVolumeRatio ν θ Λ N := by
  obtain ⟨P, hP, hμN⟩ := hμ.exists_hasProd_congruencePoints σ hfg hspan hN
  obtain ⟨Q, hQ, hνN⟩ := hν.exists_hasProd_congruencePoints τ hfg hspan hN
  change HasProd (fun v => factor v * (g v (G σ v Λ N)).toNNReal) P at hP
  change HasProd (fun v => factor v * (k v (G τ v Λ N)).toNNReal) Q at hQ
  obtain ⟨hA, ha0, haTop⟩ := hasProd_completedCongruenceLieLattice σ η hη a ha Λ hfg hspan hN
  obtain ⟨hB, hb0, hbTop⟩ := hasProd_completedCongruenceLieLattice τ θ hθ b hb Λ hfg hspan hN
  let A := η (completedIntegralLattice (σ.congruenceLieLatticeInLie Λ N))
  let B' := θ (completedIntegralLattice (τ.congruenceLieLatticeInLie Λ N))
  have hp : P * B'.toNNReal = Q * A.toNNReal := by
    apply (hP.mul hB).unique
    convert hQ.mul hA using 1
    funext v
    rw [mul_assoc, mul_assoc]
    congr 1
    simpa only [ENNReal.toNNReal_mul] using congrArg ENNReal.toNNReal (hlocal v)
  have hp' : (P / residue) * B'.toNNReal = (Q / residue) * A.toNNReal := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, hp]
  have hcross : μ (σ.congruencePoints Λ N) * B' = ν (τ.congruencePoints Λ N) * A := by
    rw [hμN, hνN, ← ENNReal.coe_toNNReal (show B' ≠ ∞ from hbTop),
      ← ENNReal.coe_toNNReal (show A ≠ ∞ from haTop), ← ENNReal.coe_mul, ← ENNReal.coe_mul]
    exact congrArg (fun x : ℝ≥0 => (x : ℝ≥0∞)) hp'
  change μ (σ.congruencePoints Λ N) / A = ν (τ.congruencePoints Λ N) / B'
  exact (ENNReal.div_eq_div_iff hb0 hbTop ha0 haTop).mpr (by simpa only [mul_comm] using hcross)

/-- At almost all places the local congruence-volume cross products agree at
every positive level. At each place the two deep-level volume factors agree. -/
def AreLocalCongruenceVolumesCompatible (σ τ : AlgebraInvolution ℚ B)
    (g : ∀ v : V, Measure (GroupV σ v)) (k : ∀ v : V, Measure (GroupV τ v))
    (a : ∀ v : V, Measure (LieV σ v)) (b : ∀ v : V, Measure (LieV τ v)) (Λ : Subring B) : Prop :=
  (∀ᶠ v : V in cofinite, ∀ N : ℕ, 0 < N →
    g v (G σ v Λ N) * b v (L τ v Λ N) = k v (G τ v Λ N) * a v (L σ v Λ N)) ∧
  ∀ v : V, ∃ c : ℝ≥0, σ.HasLocalCongruenceVolumeFactor v (a v) (g v) c ∧
    τ.HasLocalCongruenceVolumeFactor v (b v) (k v) c

/-- `AreLocalCongruenceVolumesCompatible` gives finite trace compatibility when
both local additive families have regular-trace normalization and the two group
products have common convergence factors and residue. -/
theorem AreLocalCongruenceVolumesCompatible.finiteTraceCompatible (σ τ : AlgebraInvolution ℚ B)
    {Λ : Subring B} (hfg : Λ.toAddSubgroup.FG) (hspan : Submodule.span ℚ (Λ : Set B) = ⊤)
    {μ : Measure σ.FiniteAdelicPoints} {ν : Measure τ.FiniteAdelicPoints}
    {g : ∀ v : V, Measure (GroupV σ v)} {k : ∀ v : V, Measure (GroupV τ v)}
    {a : ∀ v : V, Measure (LieV σ v)} {b : ∀ v : V, Measure (LieV τ v)}
    (ha : ∀ v, σ.HasLocalLieTraceNormalization v (a v))
    (hb : ∀ v, τ.HasLocalLieTraceNormalization v (b v))
    {factor : V → ℝ≥0} {residue : ℝ≥0}
    (hμ : σ.IsCongruenceTamagawaFiniteProduct Λ g factor residue μ)
    (hν : τ.IsCongruenceTamagawaFiniteProduct Λ k factor residue ν)
    (h : AreLocalCongruenceVolumesCompatible σ τ g k a b Λ) :
    AreFiniteCongruenceTraceCompatible σ τ μ ν Λ := by
  classical
  obtain ⟨η, hη⟩ := σ.exists_hasFiniteLieTraceNormalization Λ hfg hspan
  obtain ⟨θ, hθ⟩ := τ.exists_hasFiniteLieTraceNormalization Λ hfg hspan
  apply (AreFiniteCongruenceTraceCompatible.iff_volumeRatio_eq hη hθ hfg hspan).mpr
  let bad := (eventually_cofinite.mp h.1).toFinset
  choose c hc hc' using h.2
  choose M hM hlevel using fun v => (hc v).2 Λ hfg hspan
  choose M' hM' hlevel' using fun v => (hc' v).2 Λ hfg hspan
  refine ⟨∏ v ∈ bad, M v * M' v, Finset.prod_pos (fun v _ => mul_pos (hM v) (hM' v)),
    fun N hN hdiv => ?_⟩
  apply finiteCongruenceLieVolumeRatio_eq_of_local σ τ hfg hspan hη hθ ha hb hμ hν hN.ne'
  intro v
  by_cases hv : v ∈ bad
  · have hm : M v * M' v ∣ N := (Finset.dvd_prod_of_mem (fun v => M v * M' v) hv).trans hdiv
    rw [hlevel v N hN.ne' ((dvd_mul_right (M v) (M' v)).trans hm),
      hlevel' v N hN.ne' ((dvd_mul_left (M' v) (M v)).trans hm)]
    simp only [mul_assoc]
    exact congrArg (fun x : ℝ≥0∞ => (c v : ℝ≥0∞) * x) (mul_comm _ _)
  · have hgood : ∀ N : ℕ, 0 < N →
        g v (G σ v Λ N) * b v (L τ v Λ N) = k v (G τ v Λ N) * a v (L σ v Λ N) := by
      by_contra hneg
      exact hv ((eventually_cofinite.mp h.1).mem_toFinset.mpr hneg)
    exact hgood N hN

end Langlands.Shimura.AlgebraInvolution
