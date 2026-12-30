import Langlands.Endoscopy.LieKernel.AmbientExponentialProof
import Langlands.Endoscopy.Weighted.ExponentialNaturalityProof
import Langlands.Endoscopy.Weighted.CoverMeasures
import Langlands.Endoscopy.Weighted.ToralOrbitClosed
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.LatticeQuotientVolumeBound

/-! # A uniform volume estimate for adjoint overlaps -/

noncomputable section
namespace Langlands.Endoscopy.LieKernel.AdjointOverlap

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open Langlands.AlgebraicGeometry.PointTopology MeasureTheory MeasureTheory.Measure Filter _root_.Topology
open Langlands.HarishChandraSchwartz
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie Instances ENNReal

universe u v

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 100000

/-- The number of left cosets of `K` in `K g K` also counts the translates
of `g K g⁻¹ ∩ K` in `K`. -/
theorem coset_volume {H : Type v} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    (dg : Measure H) [dg.IsHaarMeasure] (K : Subgroup H)
    (hK : IsCompact (K : Set H)) (ho : IsOpen (K : Set H)) (g : H) :
    dg (DoubleCoset.doubleCoset g K K) * dg (conjSubgroup g K ⊓ K : Subgroup H) = dg K * dg K := by
  have hn : doubleCosetIndex K g ≠ 0 :=
    doubleCosetIndex_ne_zero_of_compact_open (⟨K, ho⟩ : OpenSubgroup H) hK g
  have ho' : IsOpen (conjSubgroup g K : Set H) :=
    ho.preimage (show Continuous (fun h : H => g⁻¹ * h * g) by fun_prop)
  have he : dg K = (doubleCosetIndex K g : ℝ≥0∞) * dg (conjSubgroup g K ⊓ K : Subgroup H) := by
    have hfin : (conjSubgroup g K ⊓ K).relIndex K ≠ 0 := by
      rw [Subgroup.inf_relIndex_right]
      exact hn
    simpa only [Subgroup.inf_relIndex_right, doubleCosetIndex] using
      measure_eq_relIndex_mul dg (show conjSubgroup g K ⊓ K ≤ K from inf_le_right)
        (ho'.inter ho).measurableSet hfin
  rw [measure_doubleCoset dg K ho.measurableSet g hn, mul_right_comm, ← he]

/-- Cover the graph over a fixed compact box by finitely many sets. Differences
of two points in the same set lie in the smaller box over `U`. -/
theorem graph_volume {V : Type v} [AddCommGroup V] [TopologicalSpace V]
    [IsTopologicalAddGroup V] [MeasurableSpace V] [BorelSpace V]
    (dx : Measure V) [dx.IsAddHaarMeasure] {B U : Set V} (hB : IsCompact B) (hU : U ∈ 𝓝 0) :
    ∃ m : ℕ, ∀ A : V →+ V,
      dx {z | z ∈ B ∧ A z ∈ B} ≤ m * dx {z | z ∈ U ∧ A z ∈ U} := by
  classical
  have hsub : (fun p : V × V => p.1 - p.2) ⁻¹' U ∈ 𝓝 (0, 0) :=
    (continuous_fst.sub continuous_snd).continuousAt.preimage_mem_nhds (by simpa using hU)
  obtain ⟨D, hD, E, hE, hDE⟩ := mem_nhds_prod_iff.mp hsub
  let W := D ∩ E
  have hW : W ∈ 𝓝 (0 : V) := inter_mem hD hE
  have hd {x y : V} (hx : x ∈ W) (hy : y ∈ W) : x - y ∈ U := @hDE (x, y) ⟨hx.1, hy.2⟩
  let N (p : V × V) := {q : V × V | q - p ∈ W ×ˢ W}
  have hN (p : V × V) : N p ∈ 𝓝 p :=
    (continuous_id.sub continuous_const).continuousAt.preimage_mem_nhds
      (by simpa using (show W ×ˢ W ∈ 𝓝 (0 : V × V) from prod_mem_nhds hW hW))
  obtain ⟨s, -, hs⟩ := (hB.prod hB).elim_nhds_subcover N (fun p _ => hN p)
  refine ⟨s.card, fun A => ?_⟩
  let T (p : V × V) := {z : V | (z, A z) ∈ N p}
  let R := {z : V | z ∈ U ∧ A z ∈ U}
  have ht (p : V × V) : dx (T p) ≤ dx R := by
    rcases (T p).eq_empty_or_nonempty with hem | ⟨w, hw⟩
    · simp [hem]
    rw [← measure_preimage_add_right dx (-w) R]
    apply measure_mono
    intro z hz
    change z - p.1 ∈ W ∧ A z - p.2 ∈ W at hz
    change w - p.1 ∈ W ∧ A w - p.2 ∈ W at hw
    change z + -w ∈ U ∧ A (z + -w) ∈ U
    rw [← sub_eq_add_neg, map_sub]
    exact ⟨by simpa only [sub_sub_sub_cancel_right] using hd hz.1 hw.1,
      by simpa only [sub_sub_sub_cancel_right] using hd hz.2 hw.2⟩
  calc
    _ ≤ dx (⋃ p ∈ s, T p) := by
      apply measure_mono
      intro z hz
      obtain ⟨p, hps, hp⟩ := Set.mem_iUnion₂.mp (hs (show (z, A z) ∈ B ×ˢ B from hz))
      exact Set.mem_iUnion₂.mpr ⟨p, hps, hp⟩
    _ ≤ ∑ p ∈ s, dx (T p) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _p ∈ s, dx R := Finset.sum_le_sum fun p _ => ht p
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]

open Langlands.GroupScheme.Lie Langlands.CharZeroLocalField Weighted.LocalExp AmbientExponentialProof in
set_option maxHeartbeats 1600000 in
/-- Near zero every exponential belongs to a prescribed neighbourhood of one. -/
theorem exp_near {K : Set (rationalPoints G)} (hK : K ∈ 𝓝 1) :
    ∀ᶠ z : Space G in 𝓝 0, ∀ h, IsLieExponential G z h → h ∈ K := by
  let := LocalGalois.localNormedField F
  let := LocalGalois.localNormedField_ultrametric F
  let := LocalGalois.localNormedField_complete F
  let := local_nonarchimedean F
  let : ProperSpace F := ProperSpace.of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F
  obtain ⟨N, ρ, hρ, hgen⟩ := exists_generating_representation G
  let := supRing F N
  let := supAlgebra F N
  let : IsUltrametricDist (Matrix (Fin N) (Fin N) F) :=
    Langlands.UltrametricMatrix.isUltrametricDist
  have : Fact (residueChar F).Prime := ⟨residueChar_prime F⟩
  obtain ⟨R, hR, hR1, hRp⟩ := exists_radius F
  have hp := residue_norm_lt_one F
  have hb := factorial_bound (norm_nat_lt_one hp) hR hR1.le hRp
  obtain ⟨e, hsrc, -, he⟩ := exists_chart hgen hR hR1.le hb hρ hp
  have h0 : (0 : Space G) ∈ e.source := by
    rw [hsrc]
    change ‖ρ.kernelDifferential F 0‖ < R
    rwa [map_zero, norm_zero]
  have he0 : e 0 = 1 := eq_one_of_matrix_eq_exp_zero hgen (he 0 h0).2
  have heK := (e.continuousAt h0).preimage_mem_nhds (show K ∈ 𝓝 (e 0) by rwa [he0])
  filter_upwards [e.open_source.mem_nhds h0, heK] with z hz hzk h hh
  exact (CartanExponentialProof.lieExponential_unique (he z hz).1 hh) ▸ (show e z ∈ K from hzk)

set_option maxHeartbeats 1200000 in
/-- In the exponential chart an adjoint overlap maps into an intersection of
conjugate subgroups, with a common positive change of Haar normalization. -/
theorem local_volume (hG : IsConnectedReductive G) (dg : Ambient G)
    (dx : Measure (Space G)) [dx.IsAddHaarMeasure] (K : Subgroup (rationalPoints G))
    (ho : IsOpen (K : Set (rationalPoints G))) :
    ∃ c : ℝ, 0 < c ∧ ∃ V ∈ 𝓝 (0 : Space G), ∀ g : rationalPoints G,
      ENNReal.ofReal c * dx {z | z ∈ V ∧ g • z ∈ V} ≤
        dg.val (conjSubgroup g K ⊓ K : Subgroup (rationalPoints G)) := by
  have : dg.val.IsHaarMeasure := dg.property
  have : dg.val.IsMulRightInvariant := haar_right hG dg.val
  have : ContinuousSMul (rationalPoints G) (Space G) := adjoint_continuous G
  obtain ⟨c, hc, U, hU, h0, -, hm⟩ := (ambientExponentialExists G hG dg dx inferInstance).exists
  obtain ⟨V, hV, hVo, hV0⟩ := mem_nhds_iff.mp
    (inter_mem (hU.mem_nhds h0) (exp_near (ho.mem_nhds K.one_mem)))
  refine ⟨c, hc, V, hVo.mem_nhds hV0, fun g => ?_⟩
  let W := {z : Space G | z ∈ V ∧ g • z ∈ V}
  have hW : IsOpen W := hVo.inter (hVo.preimage (continuous_const_smul g))
  have hW0 : (0 : Space G) ∈ W := by
    exact ⟨hV0, by change conjugation G g 0 ∈ V; rwa [map_zero]⟩
  have hmW := hm W (fun _ hz => (hV hz.1).1) hW hW0
  rw [Measure.smul_apply, smul_eq_mul] at hmW
  rw [hmW]
  conv_rhs => rw [← measure_preimage_mul_right dg.val g⁻¹, ← measure_preimage_mul dg.val g]
  apply measure_mono
  rintro a ⟨z, hz, ha⟩
  change g * a * g⁻¹ ∈ conjSubgroup g K ∧ g * a * g⁻¹ ∈ K
  constructor
  · rw [mem_conjSubgroup, ← mul_assoc, inv_mul_cancel_left, inv_mul_cancel_right]
    exact (hV hz.1).2 a ha
  · exact (hV hz.2).2 _ (((exponentialNaturality F G).2 g z).2 a ha)

set_option maxHeartbeats 1200000 in
/-- For every compact `B`, the measure of the double coset times the measure
of the adjoint overlap of `B` is uniformly bounded. -/
theorem volume (hG : IsConnectedReductive G) (dg : Ambient G)
    (dx : Measure (Space G)) [dx.IsAddHaarMeasure] {B : Set (Space G)} (hB : IsCompact B)
    (K : Subgroup (rationalPoints G)) (hK : IsCompact (K : Set (rationalPoints G)))
    (ho : IsOpen (K : Set (rationalPoints G))) :
    ∃ A : ℝ, 0 < A ∧ ∀ g : rationalPoints G,
      dg.val.real (DoubleCoset.doubleCoset g K K) * dx.real {z | z ∈ B ∧ g • z ∈ B} ≤ A := by
  have : dg.val.IsHaarMeasure := dg.property
  have : IsModuleTopology F (Space G) := ⟨rfl⟩
  have : IsTopologicalAddGroup (Space G) := IsModuleTopology.isTopologicalAddGroup F _
  obtain ⟨c, hc, V, hV, hloc⟩ := local_volume hG dg dx K ho
  obtain ⟨m, hm⟩ := graph_volume dx hB hV
  refine ⟨max 1 (m * (dg.val.real K * dg.val.real K) / c), lt_max_of_lt_left zero_lt_one, fun g => ?_⟩
  let D := DoubleCoset.doubleCoset g K K
  let R := {z : Space G | z ∈ B ∧ g • z ∈ B}
  have hb : dx R ≤ m * dx {z | z ∈ V ∧ g • z ∈ V} :=
    hm (conjugation G g).toLinearEquiv.toLinearMap.toAddMonoidHom
  have hi : dg.val D * dx R * ENNReal.ofReal c ≤ m * (dg.val K * dg.val K) := by
    calc
      _ ≤ dg.val D * (m * dx {z | z ∈ V ∧ g • z ∈ V}) * ENNReal.ofReal c :=
        mul_le_mul_left (mul_le_mul_right hb _) _
      _ = m * (dg.val D * (ENNReal.ofReal c * dx {z | z ∈ V ∧ g • z ∈ V})) := by ac_rfl
      _ ≤ m * (dg.val D * dg.val (conjSubgroup g K ⊓ K : Subgroup (rationalPoints G))) :=
        mul_le_mul_right (mul_le_mul_right (hloc g) _) _
      _ = _ := by rw [coset_volume dg.val K hK ho g]
  refine le_max_of_le_right ((le_div_iff₀ hc).2 ?_)
  have hfin : dg.val K ≠ ∞ := hK.measure_lt_top.ne
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc.le, ENNReal.toReal_natCast,
    Measure.real, D, R] using ENNReal.toReal_mono (by finiteness) hi

end Langlands.Endoscopy.LieKernel.AdjointOverlap
