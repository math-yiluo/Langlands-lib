import Langlands.Covering.KazhdanPatterson.KPInvariantTraceDensity
import Langlands.Covering.KazhdanPatterson.KPMaximalDensityDecay
import Langlands.Covering.KazhdanPatterson.KPContractingDomination
import Langlands.Covering.KazhdanPatterson.KPContractingTraceDecay
import Langlands.Covering.KazhdanPatterson.KPHeckeIntegralConjugation
import Langlands.Representation.Plancherel.FieldUnitsTopologyProof

/-! # Matched trace density with decay on contracting double cosets -/

noncomputable section
namespace Langlands.KazhdanPatterson

open MeasureTheory HarmonicAnalysis JacquetLanglands BaseChange Filter LocalFieldTopology Set
open NormalizedTwoCocycle.Extension (projection projection_surjective)
open Hecke.TestFunction (characteristic characteristic_apply)
open scoped _root_.Topology
attribute [local instance] trivialCoefficientAction

private theorem inverse_factor {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {r n : ℕ} (hn : (n : F) ≠ 0)
    (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
    (D : LocalSplitData (projection σ)) :
    letI := D.topology
    letI : MeasurableSpace σ.Extension := borel _
    ∀ (ν : Measure σ.Extension) [ν.IsHaarMeasure],
    let d (x : σ.Extension) := (kpWeylDiscriminantFactor (projection σ x) : ℂ)⁻¹
    LocallyIntegrable d ν ∧ Measurable d ∧ ∀ u x, d (u*x*u⁻¹) = d x := by
  let := D.topology
  have := D.isTopologicalGroup
  have := LocalFieldTopology.generalLinear_t2Space F r
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F r
  have := D.t2Space
  have := D.locallyCompactSpace
  have := D.totallyDisconnectedSpace
  let : MeasurableSpace σ.Extension := borel _
  have : BorelSpace σ.Extension := ⟨rfl⟩
  intro ν _ d
  refine ⟨?_, ?_, ?_⟩
  · intro x
    obtain ⟨J,hJ,hJo,hxJ,-⟩ := exists_isCompact_isClopen_subset isOpen_univ (mem_univ x)
    refine ⟨J,hJo.isOpen.mem_nhds hxJ,?_⟩
    have hi := kpDiscriminantTestMass_integrable σ D hn ν (characteristic hJo hJ)
    apply (hi.ofReal (𝕜 := ℂ)).integrableOn.congr_fun _ hJo.isOpen.measurableSet
    intro y hy
    dsimp only [d]
    rw [characteristic_apply, indicator_of_mem hy, norm_one, one_mul]
    exact Complex.ofReal_inv _
  · have hc : Continuous (fun x => kpWeylDiscriminantFactor (projection σ x)) :=
      (Real.continuous_sqrt.comp ((Plancherel.continuous_residueNormalizedAbsoluteValue F).comp
        continuous_weylDiscriminant)).comp D.continuous_projection
    exact (Complex.continuous_ofReal.comp hc).measurable.inv
  · intro u x
    have he := kpWeylDiscriminantFactor_conj (projection σ u)⁻¹ (projection σ x)
    simp only [inv_inv] at he
    simp only [d,map_mul,map_inv,he]

/-- A common neighborhood suffices for all maximal rays and all positive
powers in the conclusion about normalized trace integrals. -/
def KPContractingMatchedDensityStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] {r n : ℕ} [NeZero n] [Fintype (rootsOfUnity n F)] (hn : (n : F) ≠ 0)
    (κ : CentralTwoCocycle (GeneralLinear (r+1) F) (rootsOfUnity n F))
    (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
    (ε : FaithfulCoefficientCharacter (rootsOfUnity n F)),
    let τ := κ.pointwiseMul (determinantTwist H c)
    ∀ D : LocalSplitData (projection τ),
    letI := D.topology
    letI := D.isTopologicalGroup
    haveI := LocalFieldTopology.generalLinear_t2Space F (r+1)
    haveI := LocalFieldTopology.generalLinear_locallyCompactSpace F (r+1)
    haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F (r+1)
    haveI := D.t2Space
    haveI := D.locallyCompactSpace
    haveI := D.totallyDisconnectedSpace
    letI : MeasurableSpace τ.Extension := borel _
    letI : MeasurableSpace (GeneralLinear (r+1) F) := borel _
    haveI : BorelSpace (GeneralLinear (r+1) F) := ⟨rfl⟩
    ∀ (ν : Measure τ.Extension) [ν.IsHaarMeasure],
    let μ := ν.map (projection τ)
    ∃ hμ : μ.IsHaarMeasure, letI := hμ
    ∀ (π : SmoothRep.{0,0,0} ℂ (GeneralLinear (r+1) F)) (hs : IsSquareIntegrable π.representation),
    π.representation.IsIrreducible →
    ∃ θ : τ.Extension → ℂ, LocallyIntegrable θ ν ∧
      (∀ (f : SchwartzBruhat (GeneralLinear (r+1) F)) (ft : SchwartzBruhat τ.Extension),
        PowerTransfer.AveragedMatch hn κ H c ε f ft →
        (∫ g, ft g * θ g ∂ν) = (LocalField.residueNormalizedAbsoluteValue F (n : F) : ℂ) ^ (r+1) *
          Character.distribution μ π.representation hs.isAdmissible f) ∧
      ∃ U ∈ 𝓝 (1 : τ.Extension), ∀ l : Fin (r+1-1),
        let B := kpMaximalJacquetShape (r+1) l
        let t := kpLeviPrefixUniformizerPower τ B 1
        let q : ℂ := kpBlockJacquetCharacter B τ D hn t
        ∀ (K : OpenSubgroup τ.Extension) (hK : IsCompact (K : Set τ.Extension)),
        (K : Set τ.Extension) ⊆ U → HasKPBlockIwahoriContractions τ D hn K B →
        Tendsto (fun k : ℕ => q^k * ∫ x, kpContractingTest ν K hK t.val k x * θ x ∂ν) atTop (𝓝 0)

set_option maxHeartbeats 3000000 in
theorem kpContractingMatchedDensity : KPContractingMatchedDensityStatement := by
  intro F _ _ _ _ _ r n _ _ hn κ H c ε τ D
  let := D.topology
  have := D.isTopologicalGroup
  have := LocalFieldTopology.generalLinear_t2Space F (r+1)
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F (r+1)
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F (r+1)
  have := D.t2Space
  have := D.locallyCompactSpace
  have := D.totallyDisconnectedSpace
  let : MeasurableSpace τ.Extension := borel _
  have : BorelSpace τ.Extension := ⟨rfl⟩
  let : MeasurableSpace (GeneralLinear (r+1) F) := borel _
  have : BorelSpace (GeneralLinear (r+1) F) := ⟨rfl⟩
  intro ν _ μ
  obtain ⟨hμ,h⟩ := kpInvariantTraceDensity hn κ H c ε D ν
  refine ⟨hμ, ?_⟩
  intro π hs hi
  obtain ⟨A,θ,hA,hθ,hbound,hmeas,hinv,hzero,b,hb,hroot,hint⟩ := h π.representation hs hi
  have := LocalFieldTopology.generalLinear_secondCountableTopology F (r+1)
  have : Finite (projection τ).ker := finite_ker_projection τ hn
  have : SecondCountableTopology τ.Extension := D.secondCountableTopology (projection_surjective τ)
  let : NonarchimedeanGroup (GeneralLinear (r+1) F) := LocalFieldTopology.generalLinear_nonarchimedean F (r+1)
  let : NonarchimedeanGroup τ.Extension := D.nonarchimedeanGroup
  let U := projection τ ⁻¹' compactSlopeSet (r+1) (1 : Fˣ) 1
  refine ⟨θ,hθ,hint,U,D.continuous_projection.continuousAt.preimage_mem_nhds ?_,?_⟩
  · rw [map_one]; exact kpUnitSlope_nhds F (r+1)
  intro l B t q K hK hKU hdata
  let T := kpParabolicTriple τ D hn B
  let O := kpOppositeParabolicTriple τ D hn B
  have ht : t ∈ Subgroup.center T.M := kpLeviPrefixUniformizerPower_mem_center τ B 1
  have hg (k : ℕ) (hk : 0 < k) (L : OpenSubgroup τ.Extension)
      (hL : HasKPBlockIwahoriContractions τ D hn L B) :
      Jacquet.IsIwahoriContraction L T.U T.M O.U (t.val^k) := by
    obtain ⟨a,ha,hm⟩ := kpLeviPrefixUniformizerPower_strictProjection τ hn l
    refine hL.2.2 ⟨t^k,Subgroup.pow_mem _ ht k⟩ (a^k) ?_ ?_
    · change projection τ (t.val^k) = _
      change projection τ t.val = B.blockScalar F a at ha
      rw [map_pow,ha,map_pow]
    · intro i j hij
      simp only [Pi.pow_apply, Units.val_pow_eq_pow_val, map_pow]
      exact pow_lt_pow_left₀ (hm hij) zero_le hk.ne'
  have hc (k : ℕ) (_ : 0 < k) (m : τ.Extension) (hm : m ∈ T.M) : t.val^k*m = m*t.val^k :=
    congrArg Subtype.val (Subgroup.mem_center_iff.mp (Subgroup.pow_mem _ ht k) ⟨m,hm⟩).symm
  obtain ⟨hd,md,id'⟩ := inverse_factor hn τ D ν
  have hp (m : τ.Extension) (hm : m ∈ K.toSubgroup ⊓ T.M) :=
    kpMaximalDensityDecay F n (r+1) (Nat.succ_pos _) B rfl τ D hn π hi hs b hb θ A hA
      hbound hzero hroot ⟨m,hm.2⟩ (hKU hm.1)
  refine kpContractingDomination ν K hK T.closed_U T.closed_M T.normalizes O.normalizes t.val
    (fun k hk => hg k hk K hdata) hc ?_ hθ hmeas (fun u _ => hinv u) hd md (fun u _ => id' u)
    q (‖q‖ * A) (fun m hm => (hp m hm).1) (fun m hm => (hp m hm).2)
  intro k hk L
  obtain ⟨J,_,hJL,hJ⟩ := exists_kpBlockIwahoriContractions τ D hn _ (L.isOpen.mem_nhds L.one_mem)
  exact ⟨J,hJL,hg k hk J (hJ B)⟩

end Langlands.KazhdanPatterson
