import Langlands.Global.AdelicSpaceLevelTopologyProof
import Langlands.Global.SimilitudeCongruenceVolumeOrderIndependenceStatement
import Langlands.Global.SimilitudeFiniteLieIndex
import Langlands.Shimura.Unitary.HarrisProPLevels
import Mathlib.NumberTheory.Padics.HeightOneSpectrum

/-! # Independence of the order in finite similitude volumes -/

noncomputable section

open Filter Function MeasureTheory Module NumberField Set
open scoped BigOperators Classical ENNReal Pointwise TensorProduct

set_option autoImplicit false

namespace Langlands.Shimura.AlgebraInvolution

open Global

variable {B : Type} [Ring B] [Algebra ℚ B] [Module.Finite ℚ B]

local notation "V" => Global.FinitePlace ℚ
local notation "Fᵥ[" v "]" => FiniteCompletion ℚ v
local notation "Bᵥ[" v "]" => (Fᵥ[v] ⊗[ℚ] B)
local notation "Af" => FiniteAdeles ℚ
local notation "Bf" => (Af ⊗[ℚ] B)

private local instance : TopologicalSpace Bf := moduleTopology Af Bf

private local instance : IsTopologicalRing Bf := IsModuleTopology.isTopologicalRing Af Bf

private theorem finiteAdelicOrder_mono {Λ₁ Λ₂ : Subring B} (h : Λ₁ ≤ Λ₂) :
    finiteAdelicOrder Λ₁ ≤ finiteAdelicOrder Λ₂ := by
  apply Subring.topologicalClosure_mono
  exact Set.image_mono h

private theorem localCompletedOrder_mono {Λ₁ Λ₂ : Subring B} (h : Λ₁ ≤ Λ₂) (v : V) :
    localCompletedOrder Λ₁ v ≤ localCompletedOrder Λ₂ v :=
  Set.image_mono (finiteAdelicOrder_mono h)

private theorem exists_localCompletedOrder_eq {ι κ : Type*} [Fintype ι] [Fintype κ]
    {Λ₁ Λ₂ : Subring B} (h : Λ₁ ≤ Λ₂) {b₁ : Basis ι ℚ B} {b₂ : Basis κ ℚ B}
    (hb₁ : Submodule.span ℤ (Set.range b₁) = Λ₁.toAddSubgroup.toIntSubmodule)
    (hb₂ : Submodule.span ℤ (Set.range b₂) = Λ₂.toAddSubgroup.toIntSubmodule) :
    ∃ s : Finset V, ∀ v ∉ s, localCompletedOrder Λ₁ v = localCompletedOrder Λ₂ v := by
  have hcoeff : ∀ᶠ v in cofinite, ∀ i j,
      algebraMap ℚ (Fᵥ[v]) (b₁.repr (b₂ j) i) ∈ v.adicCompletionIntegers ℚ := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    exact (algebraMap ℚ (FiniteAdeles ℚ) (b₁.repr (b₂ j) i)).cofinite_mem_adicCompletionIntegers
  have heq : ∀ᶠ v in cofinite, localCompletedOrder Λ₁ v = localCompletedOrder Λ₂ v := by
    filter_upwards [hcoeff] with v hv
    refine le_antisymm (localCompletedOrder_mono h v) fun x hx => ?_
    rw [mem_localCompletedOrder hb₂] at hx
    refine (mem_localCompletedOrder hb₁ v x).mpr fun i => ?_
    rw [← (b₁.baseChange (Fᵥ[v])).sum_repr_mul_repr (b₂.baseChange (Fᵥ[v])) x i]
    refine Subring.sum_mem _ fun j _ => (v.adicCompletionIntegers ℚ).toSubring.mul_mem ?_ (hx j)
    rw [Basis.baseChange_apply, Basis.baseChange_repr_tmul, Algebra.smul_def, mul_one]
    exact hv i j
  exact ⟨(eventually_cofinite.mp heq).toFinset, fun v hv =>
    by simpa using hv⟩

variable [Nontrivial B]

private theorem exists_localCongruenceIndex_level (σ : AlgebraInvolution ℚ B)
    {Λ₁ Λ₂ : Subring B} (h : Λ₁ ≤ Λ₂) {ι : Type*} [Fintype ι]
    {b₁ b₂ : Basis ι ℚ B}
    (hb₁ : Submodule.span ℤ (Set.range b₁) = Λ₁.toAddSubgroup.toIntSubmodule)
    (hb₂ : Submodule.span ℤ (Set.range b₂) = Λ₂.toAddSubgroup.toIntSubmodule) (v : V) :
    ∃ M : ℕ, 0 < M ∧ ∀ N : ℕ, N ≠ 0 → M ∣ N →
      ((σ.baseChange (Fᵥ[v])).orderCongruenceSubgroup (localCompletedOrder Λ₁ v) N).IsFiniteRelIndex
        ((σ.baseChange (Fᵥ[v])).orderCongruenceSubgroup (localCompletedOrder Λ₂ v) N) ∧
      ((σ.baseChange (Fᵥ[v])).orderCongruenceSubgroup (localCompletedOrder Λ₁ v) N).relIndex
        ((σ.baseChange (Fᵥ[v])).orderCongruenceSubgroup (localCompletedOrder Λ₂ v) N) =
      ((σ.baseChange (Fᵥ[v])).orderLieAddSubgroup
        (localCompletedOrder Λ₁ v) (N : Fᵥ[v])).relIndex
        ((σ.baseChange (Fᵥ[v])).orderLieAddSubgroup (localCompletedOrder Λ₂ v) (N : Fᵥ[v])) := by
  let F := Fᵥ[v]
  let A := Bᵥ[v]
  let : Algebra ℚ F := inferInstance
  let : Algebra F A := inferInstance
  let τ := σ.baseChange F
  let : NontriviallyNormedField F := completionNormedField v
  let : CharZero F := Algebra.charZero_of_charZero ℚ F
  let : LocallyCompactSpace F := AdelicSpaceLevelTopologyProof.finiteCompletion_locallyCompactSpace ℚ v
  let : ProperSpace F := ProperSpace.of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F
  let : TopologicalSpace A := moduleTopology F A
  let : IsTopologicalRing A := IsModuleTopology.isTopologicalRing F A
  let : LieRing (F ⊗[ℚ] B) := LieRing.ofAssociativeRing
  let e := (coordinateEquiv F b₁).toHomeomorph
  let : T2Space A := e.isEmbedding.t2Space
  let : LocallyCompactSpace A := e.isClosedEmbedding.locallyCompactSpace
  let : LocallyCompactSpace τ.similitudes := σ.points_locallyCompactSpace F
  have hclosed : IsClosed (τ.similitudeLieAlgebra : Set A) :=
    τ.similitudeLieAlgebra.toSubmodule.closed_of_finiteDimensional
  let : LocallyCompactSpace τ.similitudeLieAlgebra := hclosed.locallyCompactSpace
  let : IsTopologicalAddGroup τ.similitudeLieAlgebra :=
    isTopologicalAddGroup_induced τ.similitudeLieAlgebra.subtype
  let : MeasurableSpace τ.similitudeLieAlgebra := borel _
  let : BorelSpace τ.similitudeLieAlgebra := ⟨rfl⟩
  let : MeasurableSpace τ.similitudes := borel _
  let : BorelSpace τ.similitudes := ⟨rfl⟩
  have hintegral (y : F) : ‖y‖ ≤ 1 ↔ y ∈ v.adicCompletionIntegers ℚ := by
    rw [IsDedekindDomain.HeightOneSpectrum.mem_adicCompletionIntegers]
    exact Valued.toNormedField.norm_le_one_iff
  obtain ⟨δ, hδ, hindex⟩ := τ.exists_orderCongruence_relIndex_eq
    (Measure.addHaar : Measure τ.similitudeLieAlgebra) (Measure.haar : Measure τ.similitudes)
    (localCompletedOrder Λ₁ v) (localCompletedOrder Λ₂ v) (localCompletedOrder_mono h v)
    (b₁.baseChange F) (b₂.baseChange F)
    (fun x => by simpa only [hintegral] using mem_localCompletedOrder hb₁ v x)
    (fun x => by simpa only [hintegral] using mem_localCompletedOrder hb₂ v x)
  let p := Rat.HeightOneSpectrum.natGenerator v
  have hp : Nat.Prime p := Rat.HeightOneSpectrum.prime_natGenerator v
  have hpv : (p : 𝓞 ℚ) ∈ v.asIdeal := by
    apply (Ideal.apply_mem_of_equiv_iff
      (f := Rat.IsIntegralClosure.intEquiv (𝓞 ℚ))).mp
    rw [map_natCast]
    exact (Rat.HeightOneSpectrum.natGenerator_dvd_iff v).mp (dvd_refl p)
  have hnorm : ‖(p : F)‖ < 1 := norm_natCast_adicCompletion_lt_one v hpv
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hδ hnorm
  refine ⟨p ^ k, pow_pos hp.pos _, fun N hN hdiv => hindex N hN ?_⟩
  obtain ⟨m, rfl⟩ := hdiv
  rw [Nat.cast_mul, Nat.cast_pow, norm_mul, norm_pow]
  exact (mul_le_of_le_one_right (pow_nonneg (norm_nonneg _) _)
    (IsUltrametricDist.norm_natCast_le_one F m)).trans_lt hk

private theorem exists_finiteCongruenceIndex_level (σ : AlgebraInvolution ℚ B)
    {Λ₁ Λ₂ : Subring B} (h : Λ₁ ≤ Λ₂)
    (hfg₁ : Λ₁.toAddSubgroup.FG) (hspan₁ : Submodule.span ℚ (Λ₁ : Set B) = ⊤)
    (hfg₂ : Λ₂.toAddSubgroup.FG) (hspan₂ : Submodule.span ℚ (Λ₂ : Set B) = ⊤) :
    ∃ M : ℕ, 0 < M ∧ ∀ N : ℕ, N ≠ 0 → M ∣ N →
      (σ.finiteOrderCongruenceSubgroup Λ₁ N).IsFiniteRelIndex
        (σ.finiteOrderCongruenceSubgroup Λ₂ N) ∧
      (σ.finiteOrderCongruenceSubgroup Λ₁ N).relIndex (σ.finiteOrderCongruenceSubgroup Λ₂ N) =
        (σ.congruenceLieLattice Λ₁ N).toAddSubgroup.relIndex
          (σ.congruenceLieLattice Λ₂ N).toAddSubgroup := by
  obtain ⟨b₁, hb₁⟩ := exists_order_basis_span Λ₁ hfg₁ hspan₁
  obtain ⟨c₂, hc₂⟩ := exists_order_basis_span Λ₂ hfg₂ hspan₂
  let q := Fintype.equivOfCardEq
    ((Module.finrank_eq_card_basis b₁).symm.trans (Module.finrank_eq_card_basis c₂))
  let b₂ := c₂.reindex q.symm
  have hb₂ : Submodule.span ℤ (Set.range b₂) = Λ₂.toAddSubgroup.toIntSubmodule := by
    simpa only [b₂, Basis.range_reindex] using hc₂
  obtain ⟨s, hs⟩ := exists_localCompletedOrder_eq h hb₁ hb₂
  choose M hM hindex using fun v : s => exists_localCongruenceIndex_level σ h hb₁ hb₂ v.1
  refine ⟨∏ v, M v, Finset.prod_pos (fun v _ => hM v), fun N hN hdiv => ?_⟩
  have hlocal (v : s) := hindex v N hN
    ((Finset.dvd_prod_of_mem M (Finset.mem_univ v)).trans hdiv)
  have hgroup := σ.finiteOrderCongruenceSubgroup_relIndex hb₁ hb₂ s hs hN
  have hlie := σ.completedCongruenceLieLattice_relIndex hb₁ hb₂ hfg₁ hspan₁ hfg₂ hspan₂ s hs hN
  constructor
  · rw [Subgroup.isFiniteRelIndex_iff_relIndex_ne_zero, hgroup]
    exact Finset.prod_ne_zero_iff.mpr fun v _ =>
      Subgroup.isFiniteRelIndex_iff_relIndex_ne_zero.mp (hlocal v).1
  · rw [hgroup, ← σ.map_congruenceLieLatticeInLie Λ₁ N, ← σ.map_congruenceLieLatticeInLie Λ₂ N,
      Submodule.map_toAddSubgroup, Submodule.map_toAddSubgroup,
      AddSubgroup.relIndex_map_map_of_injective _ _ Subtype.val_injective,
      σ.congruenceLieLatticeInLie_relIndex_eq_completed hb₁ h hfg₁ hspan₁ hfg₂ hspan₂ hN, hlie]
    exact Finset.prod_congr rfl fun v _ => (hlocal v).2

attribute [local instance] finiteAdelicBorel
private local instance (σ : AlgebraInvolution ℚ B) : BorelSpace σ.FiniteAdelicPoints := ⟨rfl⟩

omit [Nontrivial B] in
private theorem isClosed_congruencePoints (σ : AlgebraInvolution ℚ B) (Λ : Subring B) (N : ℕ) :
    IsClosed (σ.congruencePoints Λ N) := by
  have hu : Continuous ((σ.baseChange Af).underlyingUnit : σ.FiniteAdelicPoints → Bfˣ) :=
    continuous_fst.comp continuous_subtype_val
  have hL : IsClosed (finiteAdelicClosure (scaledLattice Λ N : Set B)) := isClosed_closure
  exact (hL.preimage ((Units.continuous_val.comp hu).sub continuous_const)).inter
    (hL.preimage ((Units.continuous_coe_inv.comp hu).sub continuous_const))

private theorem exists_orderVolume_eq_of_le (σ : AlgebraInvolution ℚ B)
    (μ : Measure σ.FiniteAdelicPoints) (hμ : μ.IsHaarMeasure) {Λ₁ Λ₂ : Subring B} (h : Λ₁ ≤ Λ₂)
    (hfg₁ : Λ₁.toAddSubgroup.FG) (hspan₁ : Submodule.span ℚ (Λ₁ : Set B) = ⊤)
    (hfg₂ : Λ₂.toAddSubgroup.FG) (hspan₂ : Submodule.span ℚ (Λ₂ : Set B) = ⊤) :
    ∃ M : ℕ, 0 < M ∧ ∀ N : ℕ, N ≠ 0 → M ∣ N →
      ∀ (b₁ : Basis (Fin (Module.finrank ℤ (σ.congruenceLieLattice Λ₁ N))) ℤ
          (σ.congruenceLieLattice Λ₁ N))
        (b₂ : Basis (Fin (Module.finrank ℤ (σ.congruenceLieLattice Λ₂ N))) ℤ
          (σ.congruenceLieLattice Λ₂ N)),
        μ (σ.congruencePoints Λ₁ N) ^ 2 *
            ENNReal.ofReal |((traceGramDet (fun i => (b₁ i : B)) : ℚ) : ℝ)| =
          μ (σ.congruencePoints Λ₂ N) ^ 2 *
            ENNReal.ofReal |((traceGramDet (fun i => (b₂ i : B)) : ℚ) : ℝ)| := by
  obtain ⟨M, hM, hlevel⟩ := σ.exists_finiteCongruenceIndex_level h hfg₁ hspan₁ hfg₂ hspan₂
  refine ⟨M, hM, fun N hN hdiv b₁ b₂ => ?_⟩
  obtain ⟨hfinite, hindex⟩ := hlevel N hN hdiv
  let J := σ.finiteOrderCongruenceSubgroup Λ₁ N
  let K := σ.finiteOrderCongruenceSubgroup Λ₂ N
  let : J.IsFiniteRelIndex K := hfinite
  have hJK : J ≤ K := by
    have hscale := Set.smul_set_mono (a := (N : Af)) (finiteAdelicOrder_mono h)
    exact fun _ hg => ⟨hscale hg.1, hscale hg.2⟩
  have hJ : σ.congruencePoints Λ₁ N = (J : Set σ.FiniteAdelicPoints) :=
    σ.congruencePoints_eq_orderCongruenceSubgroup Λ₁ hN
  have hK : σ.congruencePoints Λ₂ N = (K : Set σ.FiniteAdelicPoints) :=
    σ.congruencePoints_eq_orderCongruenceSubgroup Λ₂ hN
  have hvol : (J.relIndex K : ℝ≥0∞) * μ (σ.congruencePoints Λ₁ N) =
      μ (σ.congruencePoints Λ₂ N) := by
    have hJmeas := (σ.isClosed_congruencePoints Λ₁ N).measurableSet
    have hKmeas := (σ.isClosed_congruencePoints Λ₂ N).measurableSet
    rw [hJ] at hJmeas
    rw [hK] at hKmeas
    rw [hJ, hK]
    exact relIndex_mul_measure_of_le J K hJK hJmeas hKmeas μ
  let : Submodule.IsLattice ℚ (σ.congruenceLieLatticeInLie Λ₁ N) :=
    σ.congruenceLieLatticeInLie_isLattice Λ₁ hfg₁ hspan₁ hN
  let : Submodule.IsLattice ℚ (σ.congruenceLieLatticeInLie Λ₂ N) :=
    σ.congruenceLieLatticeInLie_isLattice Λ₂ hfg₂ hspan₂ hN
  have hgram := σ.abs_traceGramDet_eq_relIndex_sq Λ₁ Λ₂ N h b₁ b₂
  rw [← hindex] at hgram
  have hgramE := congrArg (fun q : ℚ => ENNReal.ofReal (q : ℝ)) hgram
  simp only [Rat.cast_abs, Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast,
    ENNReal.ofReal_mul (pow_nonneg (Nat.cast_nonneg _) _), ENNReal.ofReal_pow (Nat.cast_nonneg _),
    ENNReal.ofReal_natCast] at hgramE
  rw [hgramE, ← hvol, mul_pow]
  ac_rfl

end Langlands.Shimura.AlgebraInvolution

namespace Langlands.Global

open Shimura.AlgebraInvolution

/-- At sufficiently divisible levels, the trace-normalized squared finite
congruence volume is independent of the order. -/
theorem similitudeCongruenceVolumeOrderIndependence :
    SimilitudeCongruenceVolumeOrderIndependenceStatement := by
  intro B _ _ _ _ σ μ hμ Λ₁ Λ₂ hfg₁ hspan₁ hfg₂ hspan₂
  let Λ := Λ₁ ⊓ Λ₂
  let L₁ := Λ₁.toAddSubgroup.toIntSubmodule
  let L₂ := Λ₂.toAddSubgroup.toIntSubmodule
  let : Submodule.IsLattice ℚ L₁ :=
    ⟨(Submodule.fg_iff_addSubgroup_fg L₁).mpr hfg₁, hspan₁⟩
  let : Submodule.IsLattice ℚ L₂ :=
    ⟨(Submodule.fg_iff_addSubgroup_fg L₂).mpr hfg₂, hspan₂⟩
  have hΛ : Submodule.IsLattice ℚ Λ.toAddSubgroup.toIntSubmodule :=
    inferInstanceAs (Submodule.IsLattice ℚ (L₁ ⊓ L₂))
  have hfg := (Submodule.fg_iff_addSubgroup_fg _).mp hΛ.fg
  have hspan : Submodule.span ℚ (Λ : Set B) = ⊤ := hΛ.span_eq_top
  obtain ⟨M₁, hM₁, h₁⟩ := σ.exists_orderVolume_eq_of_le μ hμ
    (show Λ ≤ Λ₁ from inf_le_left) hfg hspan hfg₁ hspan₁
  obtain ⟨M₂, hM₂, h₂⟩ := σ.exists_orderVolume_eq_of_le μ hμ
    (show Λ ≤ Λ₂ from inf_le_right) hfg hspan hfg₂ hspan₂
  refine ⟨M₁ * M₂, Nat.mul_pos hM₁ hM₂, fun N hN hdiv b₁ b₂ => ?_⟩
  let L := σ.congruenceLieLattice Λ N
  let : Module.Finite ℤ L := Module.Finite.of_fg (by
    change (σ.congruenceLieLattice Λ N).FG
    rw [← σ.map_congruenceLieLatticeInLie Λ N]
    exact (σ.congruenceLieLatticeInLie_isLattice Λ hfg hspan hN.ne').fg.map _)
  let : Module.IsTorsionFree ℤ B := Module.IsTorsionFree.trans_faithfulSMul ℤ ℚ B
  let b := Module.finBasis ℤ L
  exact (h₁ N hN.ne' ((dvd_mul_right M₁ M₂).trans hdiv) b b₁).symm.trans
    (h₂ N hN.ne' ((dvd_mul_left M₂ M₁).trans hdiv) b b₂)

end Langlands.Global
