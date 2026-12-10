import Langlands.Global.SimilitudeCofiniteOrderTransport
import Langlands.Global.SimilitudeFiniteProductComparison
import Langlands.Shimura.Unitary.HarrisInnerFormLevels

/-! # Local congruence-volume transport through integral intertwiners -/

noncomputable section

set_option autoImplicit false

open Filter MeasureTheory MeasureTheory.Measure Module Set
open scoped TensorProduct ENNReal NNReal Pointwise Langlands.Shimura.AlgebraInvolution

namespace Langlands.Shimura.AlgebraInvolution

open Langlands.Global

variable {B : Type} [Ring B] [Algebra ℚ B] [Module.Finite ℚ B]

local notation "V" => FinitePlace ℚ
local notation "K" v:max => FiniteCompletion ℚ v
local notation "Bv" v:max => (K v ⊗[ℚ] B)
local notation "GroupV" s:max v:max =>
  AlgebraInvolution.similitudes (AlgebraInvolution.baseChange s (K v))
local notation "LieV" s:max v:max =>
  AlgebraInvolution.similitudeLieAlgebra (AlgebraInvolution.baseChange s (K v))
local notation "G" s:max v:max Λ:max N:max =>
  SetLike.coe (AlgebraInvolution.orderCongruenceSubgroup (AlgebraInvolution.baseChange s (K v))
    (localCompletedOrder Λ v) N)
local notation "L" s:max v:max Λ:max N:max =>
  SetLike.coe (AlgebraInvolution.orderLieAddSubgroup (AlgebraInvolution.baseChange s (K v))
    (localCompletedOrder Λ v) (N : K v))

private local instance (v : V) : TopologicalSpace (Bv v) := moduleTopology (K v) _
private local instance (v : V) : IsTopologicalRing (Bv v) :=
  IsModuleTopology.isTopologicalRing (K v) _
private local instance (s : AlgebraInvolution ℚ B) (v : V) : MeasurableSpace (GroupV s v) :=
  borel _
private local instance (s : AlgebraInvolution ℚ B) (v : V) : MeasurableSpace (LieV s v) :=
  borel _
private local instance (s : AlgebraInvolution ℚ B) (v : V) : BorelSpace (GroupV s v) := ⟨rfl⟩
private local instance (s : AlgebraInvolution ℚ B) (v : V) : BorelSpace (LieV s v) := ⟨rfl⟩
attribute [local instance] finiteAdelicBorel

omit [Module.Finite ℚ B] in
/-- The linear map induced on the local similitude Lie algebras by an intertwiner. -/
def localLieEquivOfAlgEquiv (σ τ : AlgebraInvolution ℚ B) (v : V) (e : Bv v ≃ₐ[K v] Bv v)
    (he : ∀ x, e (σ.baseChange (K v) x) = τ.baseChange (K v) (e x)) :
    LieV σ v ≃ₗ[K v] LieV τ v :=
  e.toLinearEquiv.ofSubmodules _ _ (by
    have hmem (x : Bv v) : e x ∈ LieV τ v ↔ x ∈ LieV σ v := by
      rw [mem_similitudeLieAlgebra_iff, mem_similitudeLieAlgebra_iff]
      have hsum : e (x + σ.baseChange (K v) x) = e x + τ.baseChange (K v) (e x) := by
        rw [_root_.map_add, he]
      constructor
      · rintro ⟨r, hr⟩
        exact ⟨r, e.injective (hsum.trans (hr.trans (e.commutes r).symm))⟩
      · rintro ⟨r, hr⟩
        exact ⟨r, hsum.symm.trans ((congrArg e hr).trans (e.commutes r))⟩
    ext y
    change (∃ x, x ∈ LieV σ v ∧ e x = y) ↔ y ∈ LieV τ v
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (hmem x).mpr hx
    · obtain ⟨x, rfl⟩ := e.surjective y
      exact fun hx => ⟨x, (hmem x).mp hx, rfl⟩)

omit [Module.Finite ℚ B] in
private theorem mem_smul_order_iff {v : V} (e : Bv v ≃ₐ[K v] Bv v) (Λ : Subring (Bv v))
    (hΛ : ∀ x, e x ∈ Λ ↔ x ∈ Λ) (a : K v) (x : Bv v) :
    e x ∈ a • (Λ : Set (Bv v)) ↔ x ∈ a • (Λ : Set (Bv v)) := by
  constructor
  · intro hx
    obtain ⟨y, hy, hxy⟩ := hx
    obtain ⟨z, rfl⟩ := e.surjective y
    exact ⟨z, (hΛ z).mp hy, e.injective ((map_smul e a z).trans hxy)⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨e z, (hΛ z).mpr hz, (map_smul e a z).symm⟩

variable [Nontrivial B]

private theorem isCompact_isOpen_localOrderLie (σ : AlgebraInvolution ℚ B) (v : V)
    (Λ : Subring B) (hfg : Λ.toAddSubgroup.FG) (hspan : Submodule.span ℚ (Λ : Set B) = ⊤)
    {N : ℕ} (hN : N ≠ 0) : IsCompact (L σ v Λ N) ∧ IsOpen (L σ v Λ N) := by
  let F := K v
  let A := F ⊗[ℚ] B
  let : Algebra ℚ F := inferInstance
  let : Algebra F A := inferInstance
  let τ := σ.baseChange F
  let : NontriviallyNormedField F := completionNormedField v
  let : CharZero F := Algebra.charZero_of_charZero ℚ F
  let : LocallyCompactSpace F := AdelicSpaceLevelTopologyProof.finiteCompletion_locallyCompactSpace ℚ v
  let : ProperSpace F := ProperSpace.of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F
  let : TopologicalSpace A := moduleTopology F A
  let : LieRing (F ⊗[ℚ] B) := LieRing.ofAssociativeRing
  let : T2Space A := ((coordinateEquiv F (finBasis ℚ B)).toHomeomorph.isEmbedding).t2Space
  obtain ⟨b, hb⟩ := exists_order_basis_span Λ hfg hspan
  have hintegral (y : F) : ‖y‖ ≤ 1 ↔ y ∈ v.adicCompletionIntegers ℚ := by
    rw [IsDedekindDomain.HeightOneSpectrum.mem_adicCompletionIntegers]
    exact Valued.toNormedField.norm_le_one_iff
  exact τ.isCompact_isOpen_orderLieAddSubgroup (localCompletedOrder Λ v)
    (b.baseChange F) (fun x => by simpa only [hintegral] using mem_localCompletedOrder hb v x)
    (Nat.cast_ne_zero.mpr hN)

set_option maxHeartbeats 600000 in
/-- An integral intertwiner makes the group-to-Lie volume comparison at one deep
level valid at every positive level. -/
theorem localCongruenceVolume_cross_eq_of_orderIntertwiner (σ τ : AlgebraInvolution ℚ B)
    (v : V) (Λ : Subring B) (hfg : Λ.toAddSubgroup.FG)
    (hspan : Submodule.span ℚ (Λ : Set B) = ⊤)
    (e : Bv v ≃ₐ[K v] Bv v)
    (he : ∀ x, e (σ.baseChange (K v) x) = τ.baseChange (K v) (e x))
    (hΛ : ∀ x, e x ∈ localCompletedOrder Λ v ↔ x ∈ localCompletedOrder Λ v)
    {μ : Measure (GroupV σ v)} {ν : Measure (GroupV τ v)} [μ.IsHaarMeasure] [ν.IsHaarMeasure]
    {a : Measure (LieV σ v)} {b : Measure (LieV τ v)} [a.IsAddHaarMeasure] [b.IsAddHaarMeasure]
    {c : ℝ≥0} (ha : σ.HasLocalCongruenceVolumeFactor v a μ c)
    (hb : τ.HasLocalCongruenceVolumeFactor v b ν c) {N : ℕ} (hN : N ≠ 0) :
    μ (G σ v Λ N) * b (L τ v Λ N) = ν (G τ v Λ N) * a (L σ v Λ N) := by
  let : Algebra ℚ (K v) := inferInstance
  let : NontriviallyNormedField (K v) := completionNormedField v
  let : LieRing (Bv v) := LieRing.ofAssociativeRing
  let : LocallyCompactSpace (K v) :=
    AdelicSpaceLevelTopologyProof.finiteCompletion_locallyCompactSpace ℚ v
  let : LocallyCompactSpace (GroupV τ v) := τ.points_locallyCompactSpace (K v)
  let : T2Space (Bv v) :=
    ((coordinateEquiv (K v) (finBasis ℚ B)).toHomeomorph.isEmbedding).t2Space
  let : LocallyCompactSpace (Bv v) :=
    ((coordinateEquiv (K v) (finBasis ℚ B)).toHomeomorph.isClosedEmbedding).locallyCompactSpace
  let : IsTopologicalAddGroup (Bv v) := IsModuleTopology.isTopologicalAddGroup (K v) _
  let : IsTopologicalAddGroup (LieV σ v) :=
    isTopologicalAddGroup_induced (σ.baseChange (K v)).similitudeLieAlgebra.subtype
  let : IsTopologicalAddGroup (LieV τ v) :=
    isTopologicalAddGroup_induced (τ.baseChange (K v)).similitudeLieAlgebra.subtype
  have hclosed : IsClosed (LieV τ v : Set (Bv v)) :=
    (τ.baseChange (K v)).similitudeLieAlgebra.toSubmodule.closed_of_finiteDimensional
  let : LocallyCompactSpace (LieV τ v) := hclosed.locallyCompactSpace
  let f : GroupV σ v ≃ₜ* GroupV τ v := pointsHomeomorphOfEquiv σ τ e he
  let l := (localLieEquivOfAlgEquiv σ τ v e he).toContinuousLinearEquiv
  let μ' := μ.map f
  let a' := a.map l
  let : μ'.IsHaarMeasure := f.isHaarMeasure_map μ
  let : a'.IsAddHaarMeasure := l.isAddHaarMeasure_map a
  let r := haarScalarFactor ν μ'
  let s := addHaarScalarFactor b a'
  have hGpre (n : ℕ) : f ⁻¹' (G τ v Λ n) = G σ v Λ n := by
    have hsub (x : GroupV σ v) : ((τ.baseChange (K v)).underlyingUnit (f x) : Bv v) - 1 =
        e (((σ.baseChange (K v)).underlyingUnit x : Bv v) - 1) := by
      rw [_root_.map_sub, _root_.map_one]
      rfl
    ext x
    change (f x ∈ (τ.baseChange (K v)).orderCongruenceSubgroup (localCompletedOrder Λ v) n) ↔
      x ∈ (σ.baseChange (K v)).orderCongruenceSubgroup (localCompletedOrder Λ v) n
    rw [mem_orderCongruenceSubgroup, mem_orderCongruenceSubgroup, ← _root_.map_inv f x, hsub, hsub]
    exact and_congr (mem_smul_order_iff e _ hΛ _ _) (mem_smul_order_iff e _ hΛ _ _)
  have hLpre (n : ℕ) : l ⁻¹' (L τ v Λ n) = L σ v Λ n := by
    ext x
    change e (x : Bv v) ∈ (n : K v) • (localCompletedOrder Λ v : Set (Bv v)) ↔
      (x : Bv v) ∈ (n : K v) • (localCompletedOrder Λ v : Set (Bv v))
    exact mem_smul_order_iff e _ hΛ _ _
  have hg (n : ℕ) (hn : n ≠ 0) : ν (G τ v Λ n) = (r : ℝ≥0∞) * μ (G σ v Λ n) := by
    have ho := (τ.isCompact_isOpen_localCompletedOrderCongruence Λ hfg hspan hn v).2
    rw [measure_isHaarMeasure_eq_smul_of_isOpen ν μ' ho]
    change (r : ℝ≥0∞) * (μ.map f) (G τ v Λ n) = _
    have hf : Measurable (f : GroupV σ v → GroupV τ v) := f.continuous.measurable
    rw [Measure.map_apply hf ho.measurableSet, hGpre]
  have hl (n : ℕ) (hn : n ≠ 0) : b (L τ v Λ n) = (s : ℝ≥0∞) * a (L σ v Λ n) := by
    have ho := (isCompact_isOpen_localOrderLie τ v Λ hfg hspan hn).2
    rw [measure_isAddHaarMeasure_eq_smul_of_isOpen b a' ho]
    change (s : ℝ≥0∞) * (a.map l) (L τ v Λ n) = _
    rw [Measure.map_apply l.continuous.measurable ho.measurableSet, hLpre]
  obtain ⟨m, hm, hma⟩ := ha.2 Λ hfg hspan
  obtain ⟨m', hm', hmb⟩ := hb.2 Λ hfg hspan
  let n := m * m'
  have hn : n ≠ 0 := (mul_pos hm hm').ne'
  have hc : (r : ℝ≥0∞) * ((c : ℝ≥0∞) * a (L σ v Λ n)) =
      (s : ℝ≥0∞) * ((c : ℝ≥0∞) * a (L σ v Λ n)) := calc
    _ = ν (G τ v Λ n) := by rw [hg n hn, hma n hn (dvd_mul_right m m')]
    _ = (c : ℝ≥0∞) * b (L τ v Λ n) := hmb n hn (dvd_mul_left m' m)
    _ = _ := by rw [hl n hn]; ac_rfl
  have hL := isCompact_isOpen_localOrderLie σ v Λ hfg hspan hn
  have hpos : a (L σ v Λ n) ≠ 0 := (hL.2.measure_pos a ⟨0, AddSubgroup.zero_mem _⟩).ne'
  have hrs := (ENNReal.mul_left_inj (mul_ne_zero (ENNReal.coe_ne_zero.mpr ha.1.ne') hpos)
    (ENNReal.mul_ne_top ENNReal.coe_ne_top hL.1.measure_lt_top.ne)).mp hc
  rw [hg N hN, hl N hN, hrs]
  ac_rfl

set_option maxHeartbeats 600000 in
/-- Finite adelic products for a hermitian twist are trace compatible when the
local group measures have matching deep-level factors and the two products have
the same convergence factors and residue. -/
theorem finiteTraceCompatible_hermitianTwist [IsSimpleRing B]
    (σ : AlgebraInvolution ℚ B) (hσ : σ.IsSecondKind) (h : Bˣ) (hh : σ (h : B) = h)
    {Λ : Subring B} (hfg : Λ.toAddSubgroup.FG) (hspan : Submodule.span ℚ (Λ : Set B) = ⊤)
    {μ : Measure σ.FiniteAdelicPoints} {ν : Measure (σ.hermitianTwist h hh).FiniteAdelicPoints}
    {g : ∀ v : V, Measure (GroupV σ v)} {k : ∀ v : V, Measure (GroupV (σ.hermitianTwist h hh) v)}
    {a : ∀ v : V, Measure (LieV σ v)} {b : ∀ v : V, Measure (LieV (σ.hermitianTwist h hh) v)}
    (hg : ∀ v, (g v).IsHaarMeasure) (hk : ∀ v, (k v).IsHaarMeasure)
    (ha : ∀ v, σ.HasLocalLieTraceNormalization v (a v))
    (hb : ∀ v, (σ.hermitianTwist h hh).HasLocalLieTraceNormalization v (b v))
    {factor : V → ℝ≥0} {residue : ℝ≥0}
    (hμ : σ.IsCongruenceTamagawaFiniteProduct Λ g factor residue μ)
    (hν : (σ.hermitianTwist h hh).IsCongruenceTamagawaFiniteProduct Λ k factor residue ν)
    (hfactor : ∀ v : V, ∃ c : ℝ≥0, σ.HasLocalCongruenceVolumeFactor v (a v) (g v) c ∧
      (σ.hermitianTwist h hh).HasLocalCongruenceVolumeFactor v (b v) (k v) c) :
    AreFiniteCongruenceTraceCompatible σ (σ.hermitianTwist h hh) μ ν Λ := by
  let τ := σ.hermitianTwist h hh
  refine AreLocalCongruenceVolumesCompatible.finiteTraceCompatible σ τ hfg hspan
    ha hb hμ hν ⟨?_, hfactor⟩
  filter_upwards [σ.cofiniteHermitianTwistIntertwiner_eventually hσ h hh Λ hfg hspan] with v hv
  intro N hN
  let : (g v).IsHaarMeasure := hg v
  let : (k v).IsHaarMeasure := hk v
  let : (a v).IsAddHaarMeasure := (ha v).1
  let : (b v).IsAddHaarMeasure := (hb v).1
  obtain ⟨c, hc, hc'⟩ := hfactor v
  exact (localCongruenceVolume_cross_eq_of_orderIntertwiner τ σ v Λ hfg hspan
    (σ.cofiniteHermitianTwistIntertwiner hσ h hh v) hv.1 hv.2 hc' hc hN.ne').symm

end Langlands.Shimura.AlgebraInvolution
