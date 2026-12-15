import Langlands.Covering.KazhdanPatterson.KPPrefixContractingProjector
import Langlands.Covering.KazhdanPatterson.KPContractingConjugacy
import Langlands.Covering.KazhdanPatterson.KPContractingMatchedDensity
import Langlands.Covering.KazhdanPatterson.AmbientCentralCharacterTwist
import Langlands.Group.GL.OneBlockShape

/-! # A common central measure for small tests and maximal contracting rays -/

noncomputable section
namespace Langlands.KazhdanPatterson
open MeasureTheory Filter _root_.Topology HarmonicAnalysis GeneralLinear Jacquet BaseChange
open Hecke.TestFunction HarmonicAnalysis.Distribution.RenardHecke
open NormalizedTwoCocycle.Extension (projection projection_surjective)
open GeneralLinear.Iwasawa (diagonalUnits)
attribute [local instance] trivialCoefficientAction
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace

set_option maxHeartbeats 1400000 in
def KPPrefixTestMatchingStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] {r n : ℕ} [NeZero n] [Fintype (rootsOfUnity n F)]
    (hn : (n : F) ≠ 0) (hζ : (primitiveRoots n F).Nonempty)
    (κ : CentralTwoCocycle (GeneralLinear (r+1) F) (rootsOfUnity n F))
    (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ),
    H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹ →
    let σ := κ.pointwiseMul (determinantTwist H c)
    (∀ t u : Fin (r+1) → Fˣ, σ (diagonalUnits t, diagonalUnits u) = torusPairing H c t u) →
    ∀ D : LocalSplitData (projection σ),
    letI := D.topology
    ∀ [MeasurableSpace Fˣ] [BorelSpace Fˣ] [MeasurableSpace (Subgroup.center σ.Extension)]
      [BorelSpace (Subgroup.center σ.Extension)] (μ : Measure Fˣ) [μ.IsHaarMeasure],
    ∃ ν : Measure (Subgroup.center σ.Extension), ν.IsHaarMeasure ∧
      ∃ U ∈ 𝓝 (1 : σ.Extension),
      ∀ (ε : FaithfulCoefficientCharacter (rootsOfUnity n F)) (ft : SchwartzBruhat σ.Extension),
        ((∀ y, ft y ≠ 0 → y ∈ U) ∨
          ∃ (i : Fin (r+1-1)) (K : OpenSubgroup σ.Extension) (k : ℕ),
            let B := kpMaximalJacquetShape (r+1) i
            let t := kpLeviPrefixUniformizerPower σ B 1
            IsCompact (K : Set σ.Extension) ∧ (K : Set σ.Extension) ⊆ U ∧
            HasKPBlockIwahoriContractions σ D hn K B ∧ 0 < k ∧
            ∀ y, ft y ≠ 0 → y ∈ doubleCosetSet K (t.val ^ (2*k))) →
        ∃ f : SchwartzBruhat (GeneralLinear (r+1) F),
          PowerTransfer.AveragedMatch hn κ H c ε ((Fintype.card (rootsOfUnity n F) : ℂ)⁻¹ • f.val) ft ∧
          ∀ ω : Fˣ →* ℂˣ, IsOpen (ω.ker : Set Fˣ) → AreKPCentralAverageMatching hn κ H c ε μ ν ω f ft

set_option maxHeartbeats 3000000 in
theorem kpPrefixTestMatching : KPPrefixTestMatchingStatement := by
  intro F _ _ _ _ _ r n _ _ hn hζ κ H c hH σ hσ D
  let := D.topology
  intro _ _ _ _ μ _
  have := D.isTopologicalGroup
  have := LocalFieldTopology.generalLinear_t2Space F (r+1)
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F (r+1)
  have := D.t2Space
  have := D.locallyCompactSpace
  have := LocalFieldTopology.generalLinear_secondCountableTopology F (r+1)
  have : Finite (projection σ).ker := finite_ker_projection σ hn
  have : SecondCountableTopology σ.Extension := D.secondCountableTopology (projection_surjective σ)
  let : NonarchimedeanGroup (GeneralLinear (r+1) F) := LocalFieldTopology.generalLinear_nonarchimedean F (r+1)
  let : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  obtain ⟨ν,hν,V,hV,hmatch⟩ := kpContractingCentralMatching (Nat.succ_pos r) hn hζ κ H c hH hσ D μ
  let P := determinantPowerPreimageOpenSubgroup n σ hn D
  have hpre : projection σ ⁻¹' V ∈ 𝓝 (1 : σ.Extension) :=
    D.continuous_projection.continuousAt.preimage_mem_nhds (by rw [map_one]; exact hV)
  obtain ⟨W,hW,hWV,_⟩ := exists_kpBlockIwahoriContractions σ D hn _
    (inter_mem hpre (P.isOpen.mem_nhds P.one_mem))
  refine ⟨ν,hν,W,W.isOpen.mem_nhds W.one_mem,?_⟩
  intro ε ft hs
  rcases hs with hs | ⟨i,K,k,hK,hKW,hdata,hk,hs⟩
  · let B := CuspidalSupport.LeviAdmissibility.oneBlock (r+1) (Nat.succ_pos _)
    have hi : Function.Injective (1 : Fin B.length → Fˣ) := fun x y _ =>
      (Subsingleton.elim (α := Fin 1) x y)
    have hu : B.blockScalar F 1 = 1 := map_one _
    refine hmatch B 1 hi (fun _ => ⟨1,(one_pow _).symm⟩) 1 (by exact one_mul _) ?_ ?_ ?_
      (W.toSubgroup.map (projection σ)) (hW.image D.continuous_projection) ?_ ?_ ε ft ?_
      (fun y hy => (hWV (hs y hy)).2)
    · rw [hu]; exact Subalgebra.one_mem _
    · rw [hu,inv_one]; exact Subalgebra.one_mem _
    · simp only [hu,Units.val_one,one_pow]; exact tendsto_const_nhds
    · rintro _ ⟨x,hx,rfl⟩; exact (hWV hx).1
    · intro x _; rw [hu]; exact Commute.one_right x
    · intro y hy
      refine ⟨1,projection σ y,⟨y,hs y hy,rfl⟩,?_⟩
      simp [hu]
  let B := kpMaximalJacquetShape (r+1) i
  let t := kpLeviPrefixUniformizerPower σ B 1
  let T := kpParabolicTriple σ D hn B
  let O := kpOppositeParabolicTriple σ D hn B
  have ht : t ∈ Subgroup.center T.M := kpLeviPrefixUniformizerPower_mem_center σ B 1
  have hg (m : ℕ) (hm : 0 < m) (L : OpenSubgroup σ.Extension)
      (hL : HasKPBlockIwahoriContractions σ D hn L B) :
      IsIwahoriContraction L T.U T.M O.U (t.val^m) := by
    obtain ⟨a,ha,hmono⟩ := kpLeviPrefixUniformizerPower_strictProjection σ hn i
    refine hL.2.2 ⟨t^m,Subgroup.pow_mem _ ht m⟩ (a^m) ?_ ?_
    · change projection σ (t.val^m) = _
      change projection σ t.val = B.blockScalar F a at ha
      rw [map_pow,ha,map_pow]
    · intro i j hij
      simp only [Pi.pow_apply, Units.val_pow_eq_pow_val, map_pow]
      exact pow_lt_pow_left₀ (hmono hij) zero_le hm.ne'
  have hk' : 0 < 2*k := by positivity
  have hc (m : σ.Extension) (hm : m ∈ T.M) : t.val^(2*k)*m = m*t.val^(2*k) :=
    congrArg Subtype.val (Subgroup.mem_center_iff.mp (Subgroup.pow_mem _ ht (2*k)) ⟨m,hm⟩).symm
  have hconj := kpContractingConjugacy K hK T.closed_U T.closed_M T.normalizes O.normalizes
    _ (hg _ hk' K hdata) hc (by
      intro L
      obtain ⟨J,_,hJL,hJ⟩ := exists_kpBlockIwahoriContractions σ D hn _ (L.isOpen.mem_nhds L.one_mem)
      exact ⟨J,hJL,hg _ hk' J (hJ B)⟩)
  obtain ⟨a,hd,ha,hp,e,he,hz,hi,hl⟩ := kpPrefixContractingProjector σ i k hk
  change projection σ (t.val^(2*k)) = B.blockScalar F a ^ n at hp
  let M := K.toSubgroup ⊓ T.M
  have hM : IsCompact (M : Set σ.Extension) := hK.inter_right T.closed_M
  refine hmatch B a hd ha e he hz hi hl (M.map (projection σ)) (hM.image D.continuous_projection)
    ?_ ?_ ε ft ?_ ?_
  · rintro _ ⟨x,hx,rfl⟩; exact (hWV (hKW hx.1)).1
  · rintro _ ⟨x,hx,rfl⟩
    obtain ⟨m,hm⟩ : projection σ x ∈ B.leviSubgroup F := hx.2
    rw [← hm]
    exact (show Commute (B.blockScalarLevi F a) m from B.blockScalarLevi_commute F a m).symm.map
      (B.leviEmbedding F)
  · intro y hy
    obtain ⟨u,_,m,hm,hy'⟩ := hconj y (hs y hy)
    refine ⟨projection σ u,projection σ m,⟨m,hm,rfl⟩,?_⟩
    rw [hy',map_mul,map_mul,map_mul,map_inv,hp]
  · intro y hy
    obtain ⟨u,hu,m,hm,hy'⟩ := hconj y (hs y hy)
    have hgP : t.val ^ (2*k) ∈ P := by
      change projection σ (t.val ^ (2*k)) ∈ determinantPowerSubgroup n (r+1) F
      rw [hp,mem_determinantPowerSubgroup,map_pow]
      exact ⟨_,rfl⟩
    have huP : u ∈ P := (hWV (hKW hu)).2
    rw [hy']
    exact P.mul_mem (P.mul_mem huP (P.mul_mem (hWV (hKW hm.1)).2 hgP)) (P.inv_mem huP)

end Langlands.KazhdanPatterson
