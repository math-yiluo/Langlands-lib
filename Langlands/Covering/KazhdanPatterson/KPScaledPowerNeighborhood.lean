import Langlands.Group.GL.DeterminantNormDegree
import Langlands.Covering.KazhdanPatterson.KPRegularPowerJacobian
import Langlands.Covering.KazhdanPatterson.KPSmallStarSign
import Langlands.Covering.KazhdanPatterson.KPRegularStarContinuity
import Langlands.Covering.KazhdanPatterson.KPSectionTest
import Langlands.Endoscopy.Weighted.OrbitalSlicesProof
import Langlands.Topology.LocallyProfiniteProof

/-! # The star map and the Weyl ratio on a small subgroup -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Langlands.KazhdanPatterson
open BaseChange JacquetLanglands HarmonicAnalysis Filter _root_.Topology LocalField
open NormalizedTwoCocycle.Extension (inl projection)
open GeneralLinear (scalar determinant)
attribute [local instance] trivialCoefficientAction LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace LocalFieldTopology.generalLinear_totallyDisconnectedSpace
open scoped Classical

namespace EllipticTrace
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {r n : ℕ}

private theorem det_continuous (n r : ℕ) :
    Continuous (fun x : GeneralLinear r F => (kpPowerLinearTerm n x).det) := by
  let b := Matrix.stdBasis F (Fin r) (Fin r)
  simp_rw [← LinearMap.det_toMatrix b]
  apply Continuous.matrix_det
  refine continuous_pi fun i => continuous_pi fun j => ?_
  let : IsModuleTopology F (Matrix (Fin r) (Fin r) F) :=
    inferInstanceAs (IsModuleTopology F (Fin r → Fin r → F))
  have hr : Continuous (fun X : Matrix (Fin r) (Fin r) F => b.repr X i) :=
    IsModuleTopology.continuous_of_linearMap ((Finsupp.lapply i).comp b.repr.toLinearMap)
  simp only [LinearMap.toMatrix_apply]
  apply hr.comp
  change Continuous (fun x : GeneralLinear r F => kpPowerLinearTerm n x (b j))
  simp only [kpPowerLinearTerm,LinearMap.sum_apply,← kpLinearAdjoint_pow,linearAdjoint_apply]
  fun_prop

private theorem weyl_ratio (r : ℕ) (hn : (n : F) ≠ 0) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ x in 𝓝 (1 : GeneralLinear r F), IsRegularSemisimple (x ^ n) →
      kpWeylDiscriminantFactor (x ^ n) = a * kpWeylDiscriminantFactor x := by
  let v := residueNormalizedAbsoluteValue F
  let d := (kpPowerLinearTerm n (1 : GeneralLinear r F)).det
  have hd : d ≠ 0 := by
    have h : linearAdjoint (1 : GeneralLinear r F) = 1 := by
      apply LinearMap.ext
      intro X
      simp [linearAdjoint_apply]
    simp only [d,kpPowerLinearTerm,h,one_pow,Finset.sum_const,Finset.card_range]
    rw [← Nat.cast_smul_eq_nsmul F n,LinearMap.det_smul,map_one,mul_one]
    exact pow_ne_zero _ hn
  have hv := v.pos hn
  have hpos := div_pos (v.pos hd) (pow_pos hv r)
  refine ⟨Real.sqrt (v d / v n ^ r),Real.sqrt_pos.mpr hpos,?_⟩
  filter_upwards [((det_continuous (F := F) n r).tendsto 1).eventually
    (Endoscopy.Weighted.Unramified.eventually_residueNormalizedAbsoluteValue_eq hd)] with x hx hr
  have h := congrArg v (kpRegularPowerJacobian x hr)
  rw [map_mul,map_mul,map_pow] at h
  have he : v (weylDiscriminant (x^n)) = v d / v n ^ r * v (weylDiscriminant x) := by
    rw [div_mul_eq_mul_div,eq_div_iff (pow_pos hv r).ne',mul_comm,← h,show v (kpPowerLinearTerm n x).det = v d from hx]
  change Real.sqrt (v _) = _ * Real.sqrt (v _)
  rw [he,Real.sqrt_mul hpos.le]

variable [CharZero F]

private theorem invariant_sheet [NeZero r] (hn : (n : F) ≠ 0)
    (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
    (D : LocalSplitData (projection σ)) :
    letI := D.topology
    ∃ S : Subgroup σ.Extension, IsOpen (S : Set σ.Extension) ∧ IsCompact (S : Set σ.Extension) ∧
      Set.InjOn (projection σ) S ∧ ∀ x ∈ S, ∀ a : σ.Extension,
        projection σ (a * x * a⁻¹) ∈ S.map (projection σ) → a * x * a⁻¹ ∈ S := by
  let R := Matrix (Fin r) (Fin r) F
  have : IsModuleTopology F R := inferInstanceAs (IsModuleTopology F (Fin r → Fin r → F))
  have : IsSemisimpleRing (Module.End F (Fin r → F)) := IsSemisimpleRing.moduleEnd F _
  have : IsSemisimpleRing R := Matrix.toLinAlgEquiv'.symm.toRingEquiv.isSemisimpleRing
  let := D.topology
  have := D.isTopologicalGroup
  have := D.t2Space
  have := D.locallyCompactSpace
  have := D.totallyDisconnectedSpace
  have hA (a : rootsOfUnity n F) : a^n = 1 := Subtype.ext a.property
  obtain ⟨L,hL⟩ := kpInvariantSection_one F σ D hn hA
  let x : L.domain := ⟨1,hL⟩
  let k := (L.lift x)⁻¹
  have hk : projection σ k = 1 := by
    rw [show k = (L.lift x)⁻¹ from rfl,map_inv,show projection σ (L.lift x) = 1 from Units.ext (L.projects x),inv_one]
  let T := L.translate k hk
  have hv := BaseChange.finiteAlgebra_isOpenEmbedding_unitsVal (F := F) (A := R)
  have hT : IsOpenEmbedding T.lift := by
    apply D.isLocalHomeomorph_projection.isOpenEmbedding_of_comp _ T.continuous
    apply hv.isLocalHomeomorph.isOpenEmbedding_of_comp _ (D.continuous_projection.comp T.continuous)
    rw [show (Units.val : Rˣ → R) ∘ (projection σ ∘ T.lift) = Subtype.val from funext T.projects]
    exact T.clopen.2.isOpenEmbedding_subtypeVal
  have h1 : (1 : σ.Extension) ∈ Set.range T.lift := ⟨x,inv_mul_cancel _⟩
  obtain ⟨S,hc,hs⟩ := (Topology.LocallyProfiniteProof.vanDantzig σ.Extension).mp
    Topology.isLocallyProfinite_of_mathlib |>.2 _ (hT.isOpen_range.mem_nhds h1)
  have hi : Set.InjOn (projection σ) (Set.range T.lift) := by
    rintro _ ⟨u,rfl⟩ _ ⟨v,rfl⟩ he
    exact congrArg T.lift (Subtype.ext ((T.projects u).symm.trans
      ((congrArg Units.val he).trans (T.projects v))))
  refine ⟨S.toSubgroup,S.isOpen,hc,hi.mono hs,?_⟩
  intro y hy a ha
  obtain ⟨z,hz,he⟩ := ha
  have hm : a*y*a⁻¹ ∈ Set.range T.lift := by
    obtain ⟨u,rfl⟩ := hs hy
    exact ⟨_,T.conjugate a u⟩
  exact hi (hs hz) hm he ▸ hz

end EllipticTrace
open EllipticTrace

/-- The section is stable under conjugation whenever both projections are in its image.
The Weyl ratio is constant on the regular-power locus sufficiently near one. -/
def KPScaledPowerNeighborhoodStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] {r n : ℕ} [NeZero r] [NeZero n] [Fintype (rootsOfUnity n F)]
    (hn : (n : F) ≠ 0) (K : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
    (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ),
    let σ := K.pointwiseMul (determinantTwist H c)
    ∀ D : LocalSplitData (projection σ), letI := D.topology
    ∃ (S : Subgroup σ.Extension) (W : Set (GeneralLinear r F)) (d : ℝ),
      IsOpen (S : Set σ.Extension) ∧ IsCompact (S : Set σ.Extension) ∧ Set.InjOn (projection σ) S ∧
      (∀ x ∈ S, ∀ a : σ.Extension, projection σ (a*x*a⁻¹) ∈ S.map (projection σ) → a*x*a⁻¹ ∈ S) ∧
      W ∈ 𝓝 1 ∧ 0 < d ∧ (∀ a : rootsOfUnity n F, scalar a.val ∈ W → a = 1) ∧
      ∀ x ∈ W, x ∈ S.map (projection σ) ∧ (IsRegularSemisimple (x ^ n) →
        kpTwistedStarMap hn K H c x ∈ S ∧ kpWeylDiscriminantFactor (x^n) = d * kpWeylDiscriminantFactor x)

theorem kpScaledPowerNeighborhood : KPScaledPowerNeighborhoodStatement := by
  intro F _ _ _ _ _ r n _ _ _ hn K H c σ D
  let := D.topology
  have := D.isTopologicalGroup
  obtain ⟨S,ho,hc,hi,hs⟩ := invariant_sheet hn σ D
  obtain ⟨d,hd,hw⟩ := weyl_ratio r hn
  have hU : (S.map (projection σ) : Set (GeneralLinear r F)) ∈ 𝓝 1 :=
    (D.isOpenMap_projection _ ho).mem_nhds ⟨1,S.one_mem,map_one _⟩
  let Z := (fun a : rootsOfUnity n F => (scalar a.val : GeneralLinear r F)) '' ({1} : Set _)ᶜ
  have hZ : Z.Finite := (Set.toFinite _).image _
  have h1 : (1 : GeneralLinear r F) ∈ Zᶜ := by
    rintro ⟨a,ha,h⟩
    exact ha (Subtype.ext (GeneralLinear.scalar_injective (NeZero.pos r) (h.trans (map_one scalar).symm)))
  let W := (S.map (projection σ) : Set (GeneralLinear r F)) ∩ Zᶜ ∩
    {x | IsRegularSemisimple (x^n) → kpTwistedStarMap hn K H c x ∈ S ∧
      kpWeylDiscriminantFactor (x^n) = d * kpWeylDiscriminantFactor x}
  refine ⟨S,W,d,ho,hc,hi,hs,?_,hd,fun a ha => Classical.byContradiction fun h => ha.1.2 ⟨a,h,rfl⟩,
    fun _ hx => ⟨hx.1.1,hx.2⟩⟩
  apply inter_mem (inter_mem hU (hZ.isClosed.isOpen_compl.mem_nhds h1))
  filter_upwards [hU,hw,kpSmallStarSign F r,kpDeterminantStarCorrection_eventually hn H c (1 : GeneralLinear r F)]
    with x hx hw' hsign hdet hr
  refine ⟨?_,hw' hr⟩
  have hcorr : kpDeterminantStarCorrection H c x = 1 := by
    rw [hdet,kpDeterminantStarCorrection,map_one,map_one,one_zpow]
  have hpow : kpNthPowerLift σ n x ∈ S := by
    obtain ⟨y,hy,rfl⟩ := hx
    rw [← pow_eq_kpNthPowerLift σ (fun a => Subtype.ext a.property)]
    exact S.pow_mem hy n
  rw [kpTwistedStarMap,hcorr,map_one,one_mul,kpStarMap]
  by_cases he : Even n
  · rw [dite_eq_left he]
    change inl σ (kpSignRootOfUnity he (kpStarSign x)) * kpNthPowerLift σ n x ∈ S
    rw [hsign (kpRegular_of_regular_pow hr),map_one,map_one,one_mul]
    exact hpow
  · rw [dite_eq_right he]
    exact hpow

#check KPScaledPowerNeighborhoodStatement
end Langlands.KazhdanPatterson
