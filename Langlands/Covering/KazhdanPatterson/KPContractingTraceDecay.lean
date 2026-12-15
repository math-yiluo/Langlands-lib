import Langlands.Covering.KazhdanPatterson.KPJacquetTraceDecay
import Langlands.Covering.KazhdanPatterson.KPFixedCentreContractingTest
import Langlands.Covering.KazhdanPatterson.KPMaximalRay

/-! # Decay of positive sums of contracting double-coset traces -/

noncomputable section
namespace Langlands.KazhdanPatterson

open MeasureTheory HarmonicAnalysis Jacquet Filter Module.End
open NormalizedTwoCocycle.Extension (projection)
open scoped _root_.Topology
attribute [local instance] trivialCoefficientAction

set_option maxHeartbeats 800000 in
theorem kpStrict_of_contracting_trace {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
    (K : OpenSubgroup G) (hK : IsCompact (K : Set G))
    {N M O : Subgroup G} (hMN : M ≤ Subgroup.normalizer N) (t : Subgroup.center M)
    (hg : IsIwahoriContraction K N M O t.val.val)
    {ι : Type} [Fintype ι] (π : ι → SmoothRep.{0,0,0} ℂ G) (hπ : ∀ j, (π j).IsAdmissible)
    (m : ι → ℝ) (hm : ∀ j, 0 < m j) (q : ℂ) (d : ℕ) (hd : 0 < d)
    (hc : Tendsto (fun k : ℕ => q ^ (d*k) * ∑ j, (m j : ℂ) *
      Character.distribution μ (π j).representation (hπ j) (kpContractingTest μ K hK t.val.val (d*k)))
      atTop (𝓝 0)) (i : ι) (a : ℂ) (v : Coinvariants (π i).representation N) (hv : v ≠ 0)
    (hfix : v ∈ fixedVectors (action (π i).representation N M hMN) (K.toSubgroup.comap M.subtype))
    (he : q • action (π i).representation N M hMN t.val v = a • v) : ‖a‖ < 1 := by
  let W := fun j => fixedVectors (action (π j).representation N M hMN) (K.toSubgroup.comap M.subtype)
  have : ∀ j, FiniteDimensional ℂ (W j) := fun j =>
    finiteDimensional_fixedVectors_action_of_iwahoriContraction (π j).representation (hπ j).1
      hK hg hMN ((hπ j).2 K)
  let A : ∀ j, Module.End ℂ (W j) := fun j => q •
    elementaryJacquetAction (π j).representation N M hMN K.toSubgroup t
  have hA : (A i).HasEigenvalue a := hasEigenvalue_of_hasEigenvector (x := ⟨v,hfix⟩)
    ⟨mem_eigenspace_iff.mpr (Subtype.ext he),fun h => hv (congrArg Subtype.val h)⟩
  suffices h : ‖a ^ d‖ < 1 by
    rw [norm_pow] at h
    exact lt_of_not_ge fun ha => h.not_ge (one_le_pow₀ ha)
  let : ∀ j, AddCommGroup (W j) := fun _ => inferInstance
  let : ∀ j, Module ℂ (W j) := fun _ => inferInstance
  refine kpPositiveTraceDecay (ι := ι) (V := fun j => W j) (fun j => A j ^ d) m hm ?_ i _ (hA.pow d)
  apply hc.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  unfold A
  rw [distribution_kpContractingTest_jacquet μ K hK hMN t (π j).representation (hπ j) hg (Nat.mul_pos hd hk),
    ← pow_mul, smul_pow, map_smul, smul_eq_mul, mul_left_comm]

def KPContractingTraceDecayStatement : Prop :=
  ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (r n : ℕ) (hn : (n : F) ≠ 0)
    (σ : CentralTwoCocycle (GeneralLinear (r+1) F) (rootsOfUnity n F))
    (D : LocalSplitData (projection σ)) (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
    (ι : Type) (π : ι → KPGenuineSmoothRep.{0,0} σ D.topology ε) (i : ι),
    letI := D.topology
    haveI := D.isTopologicalGroup
    haveI := LocalFieldTopology.generalLinear_t2Space F (r+1)
    haveI := LocalFieldTopology.generalLinear_locallyCompactSpace F (r+1)
    haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F (r+1)
    haveI := D.t2Space
    haveI := D.locallyCompactSpace
    haveI := D.totallyDisconnectedSpace
    letI : MeasurableSpace σ.Extension := borel _
    haveI : BorelSpace σ.Extension := ⟨rfl⟩
    let Q := σ.Extension ⧸ Subgroup.center σ.Extension
    letI : MeasurableSpace Q := borel Q
    haveI : BorelSpace Q := ⟨rfl⟩
    ∀ (μ : Measure σ.Extension) [μ.IsHaarMeasure] (ν : Measure Q) [ν.IsHaarMeasure]
      (hπ : ∀ j, (π j).obj.IsAdmissible), Nonempty (UnitaryCentralCharacter (π i).obj.representation) →
      (∀ l : Fin (r+1-1), let B := kpMaximalJacquetShape (r+1) l
        let t := kpLeviPrefixUniformizerPower σ B 1
        let q : ℂ := kpBlockJacquetCharacter B σ D hn t
        ∃ U ∈ 𝓝 (1 : σ.Extension), ∀ (K : OpenSubgroup σ.Extension) (hK : IsCompact (K : Set σ.Extension)),
          (K : Set σ.Extension) ⊆ U → HasKPBlockIwahoriContractions σ D hn K B →
          ∃ (s : Finset ι) (_ : i ∈ s) (m : s → ℝ) (_ : ∀ j, 0 < m j) (d : ℕ), 0 < d ∧
            Tendsto (fun k : ℕ => q ^ (d*k) * ∑ j : s, (m j : ℂ) *
              Character.distribution μ (π j.val).obj.representation (hπ j.val)
                (kpContractingTest μ K hK t.val (d*k))) atTop (𝓝 0)) →
      (π i).obj.IsSquareIntegrableModuloCenter ν

set_option maxHeartbeats 2200000 in
theorem kpContractingTraceDecay : KPContractingTraceDecayStatement := by
  intro F _ _ _ _ r n hn σ D ε ι π i
  let := D.topology
  have := D.isTopologicalGroup
  have := LocalFieldTopology.generalLinear_t2Space F (r+1)
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F (r+1)
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F (r+1)
  have := D.t2Space
  have := D.locallyCompactSpace
  have := D.totallyDisconnectedSpace
  let : MeasurableSpace σ.Extension := borel _
  have : BorelSpace σ.Extension := ⟨rfl⟩
  let : MeasurableSpace (σ.Extension ⧸ Subgroup.center σ.Extension) := borel _
  have : BorelSpace (σ.Extension ⧸ Subgroup.center σ.Extension) := ⟨rfl⟩
  intro Q μ _ ν _ hπ hu h
  apply kpCasselmanSufficiency F (r+1) n (Nat.succ_pos _) hn σ D ε (π i) ν hu
  intro l B J
  let T := kpParabolicTriple σ D hn B
  let t : Subgroup.center T.M :=
    ⟨kpLeviPrefixUniformizerPower σ B 1, kpLeviPrefixUniformizerPower_mem_center σ B 1⟩
  let q : ℂ := kpBlockJacquetCharacter B σ D hn t.val
  have hJ : J.IsAdmissible := kpJacquetAdmissibility F (r+1) n σ D hn B (π i).obj (hπ i)
  apply TemperedSummand.strict_of_eigenvalues t hJ
  intro a ha
  obtain ⟨x,hx⟩ := ha.exists_hasEigenvector
  let e : J.representation.Equiv
      (characterTwistedAction (π i).obj.representation T.U T.M T.normalizes T.inverseHalfModulus) :=
    kpNormalizedJacquetCoinvariantEquiv B σ D hn ε (π i)
  let v := e.toLinearEquiv x
  have hv : v ≠ 0 := fun h0 => hx.2 (e.toLinearEquiv.injective (h0.trans (map_zero e.toLinearEquiv).symm))
  have he : q • action (π i).obj.representation T.U T.M T.normalizes t.val v = a • v := by
    exact (LinearMap.congr_fun (e.isIntertwining' t.val) x).symm.trans
      ((congrArg e.toLinearEquiv hx.apply_eq_smul).trans (map_smul e.toLinearEquiv a x))
  obtain ⟨L,hL⟩ := Jacquet.isSmooth_action (π i).obj.representation T.U T.M T.normalizes
    (π i).obj.isSmooth v
  obtain ⟨W,hW,hWL⟩ := isOpen_induced_iff.mp L.isOpen
  have h1 : (1 : σ.Extension) ∈ W := by
    have hmem : (1 : T.M) ∈ (Subtype.val : T.M → σ.Extension) ⁻¹' W := by rw [hWL]; exact L.one_mem
    exact hmem
  obtain ⟨U,hU,hc⟩ := h l
  obtain ⟨K,hK,hsub,hdata⟩ := exists_kpBlockIwahoriContractions σ D hn _ (inter_mem hU (hW.mem_nhds h1))
  have hvK : v ∈ fixedVectors (action (π i).obj.representation T.U T.M T.normalizes)
      (K.toSubgroup.comap T.M.subtype) := by
    intro y
    have hy : (y : T.M) ∈ (L : Set T.M) := by rw [← hWL]; exact (hsub y.property).2
    exact hL ⟨y.val,hy⟩
  obtain ⟨b,hb,hmono⟩ := kpLeviPrefixUniformizerPower_strictProjection σ hn l
  have hg := (hdata B).2.2 t b hb hmono
  obtain ⟨s,hi,m,hm,d,hd,ht⟩ := hc K hK (fun _ hy => (hsub hy).1) (hdata B)
  exact kpStrict_of_contracting_trace μ K hK T.normalizes t hg (fun j : s => (π j.val).obj)
    (fun j => hπ j.val) m hm q d hd ht ⟨i,hi⟩ a v hv hvK he

#check KPContractingTraceDecayStatement
end Langlands.KazhdanPatterson
