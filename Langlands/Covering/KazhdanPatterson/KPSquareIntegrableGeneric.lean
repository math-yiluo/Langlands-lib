import Langlands.Covering.KazhdanPatterson.KPSquareWhittakerRestriction
import Langlands.Covering.KazhdanPatterson.KPWhittakerCuspidalPieceProof
import Langlands.Covering.KazhdanPatterson.KPIntertwiningCoordinates
import Langlands.Covering.KazhdanPatterson.KPGenericFamilyFinite

/-! # Genericity of irreducible square-integrable cover representations -/

noncomputable section

namespace Langlands.KazhdanPatterson

open MeasureTheory HarmonicAnalysis ValuativeRel Conductor Filter PrincipalLayer
open NormalizedTwoCocycle.Extension (projection projection_surjective)

attribute [local instance] trivialCoefficientAction

/-- Irreducible square-integrable representations of the locally split central
extension are generic for every nontrivial unitary additive character. -/
def KPSquareIntegrableGenericStatement : Prop :=
  ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (r n : ℕ) (σ : CentralTwoCocycle (GeneralLinear (r+1) F) (rootsOfUnity n F))
    (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0),
    letI := D.topology
    letI := D.isTopologicalGroup
    let Q := σ.Extension ⧸ Subgroup.center σ.Extension
    letI : MeasurableSpace Q := borel Q
    letI : BorelSpace Q := ⟨rfl⟩
    ∀ (μ : Measure Q) [μ.IsHaarMeasure] (V : Type) [AddCommGroup V] [Module ℂ V]
      (ρ : Representation ℂ σ.Extension V), ρ.IsIrreducible → IsSquareIntegrableModCenter ρ μ →
      ∀ ψ : UnitaryAdditiveCharacter F, Nontrivial (kpWhittakerFunctionals σ D hn ψ ρ)

set_option maxHeartbeats 800000 in
theorem kpSquareIntegrableGeneric : KPSquareIntegrableGenericStatement := by
  intro F _ _ _ _ r n σ D hn
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let : LocallyCompactSpace (GeneralLinear (r+1) F) := LocalFieldTopology.generalLinear_locallyCompactSpace F _
  let : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  let : NonarchimedeanGroup (GeneralLinear (r+1) F) := valuativeGeneralLinearNonarchimedean F _
  let : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  intro Q μ _ V _ _ ρ hρ hs ψ
  let : MeasurableSpace Q := borel Q
  let : BorelSpace Q := ⟨rfl⟩
  have hco : ∀ K : OpenSubgroup σ.Extension, ∃ L : OpenSubgroup σ.Extension,
      IsCompact (L : Set σ.Extension) ∧ L ≤ K := by
    intro K
    obtain ⟨L,hL,hLK⟩ := compactOpenSubgroupBasis σ.Extension (K : Set σ.Extension) K.mem_nhds_one
    exact ⟨L,hL,hLK⟩
  obtain ⟨Λ,hΛ,hw⟩ := MirabolicRank.kpSquareWhittakerRestriction F ψ r σ.Extension
    (kpMirabolicPreimage σ) V (projection σ) (kpMirabolicCover σ D hn)
    (kpMirabolicPreimage σ).subtype ρ μ D.continuous_projection (projection_surjective σ)
    σ.ker_projection_le_center continuous_subtype_val (fun _ => rfl) hco hρ hs
  have hm : Λ ∈ kpWhittakerFunctionals σ D hn ψ ρ := by
    apply (mem_kpWhittakerFunctionals σ D hn ψ ρ Λ).mpr
    intro x v
    have he := hw (kpWhittakerProjection σ D hn x) v
    change Λ (ρ (kpUpperUnipotentLift σ hn (kpWhittakerProjection σ D hn x)) v) =
      (Whittaker.entrywiseCharacter ψ.complex (r+1) (kpWhittakerProjection σ D hn x) : ℂ) • Λ v at he
    rw [← kpWhittakerLift_val σ D hn, kpWhittakerLift_projection,
      Whittaker.entrywiseCharacter_apply_sum, smul_eq_mul] at he
    rw [kpWhittakerCharacter_apply]
    exact he
  exact ⟨⟨⟨Λ,hm⟩,0,fun h => hΛ (congrArg Subtype.val h)⟩⟩

/-- A cofinal upper bound on the summed principal dimensions suffices for
finiteness of families of tuples of irreducible square-integrable representations. -/
theorem kpSquareIntegrableFamilyFinite
    (T : Type) [Fintype T] (F : T → Type) [∀ v, Field (F v)] [∀ v, ValuativeRel (F v)]
    [∀ v, TopologicalSpace (F v)] [∀ v, IsNonarchimedeanLocalField (F v)] (r n : ℕ)
    (σ : ∀ v, CentralTwoCocycle (GeneralLinear (r+1) (F v)) (rootsOfUnity n (F v)))
    (D : ∀ v, LocalSplitData (projection (σ v))) (hn : ∀ v, (n : F v) ≠ 0) :
    letI : ∀ v, TopologicalSpace (σ v).Extension := fun v => (D v).topology
    letI : ∀ v, IsTopologicalGroup (σ v).Extension := fun v => (D v).isTopologicalGroup
    let Q := fun v => (σ v).Extension ⧸ Subgroup.center (σ v).Extension
    letI : ∀ v, MeasurableSpace (Q v) := fun v => borel (Q v)
    letI : ∀ v, BorelSpace (Q v) := fun _ => ⟨rfl⟩
    ∀ (μ : ∀ v, Measure (Q v)) [∀ v, (μ v).IsHaarMeasure]
      (S : ∀ v, OpenSubgroup (σ v).Extension), (∀ v, IsCompact (S v : Set (σ v).Extension) ∧
      Set.InjOn (projection (σ v)) (S v : Set (σ v).Extension)) →
    ∀ (ι : Type) (W : ι → T → Type) [∀ i v, AddCommGroup (W i v)] [∀ i v, Module ℂ (W i v)]
      (ρ : ∀ i v, Representation ℂ (σ v).Extension (W i v)),
    (∀ i v, (ρ i v).IsIrreducible ∧ IsSquareIntegrableModCenter (ρ i v) (μ v)) →
    let d := fun i m => ∏ v, Module.finrank ℂ
      (fixedVectors (ρ i v) (upstairs (projection (σ v)) (S v) (m * 2)))
    ∀ C : ℝ, (∃ᶠ m in atTop, (Summable fun i => (d i m : ℂ)) ∧
      ‖∑' i, (d i m : ℂ)‖ ≤ C * (↑(∏ v, (Nat.card 𝓀[F v]) ^ (m*((r+1)*r))) : ℝ)) →
    Finite ι := by
  intro Q μ _ S hS ι W _ _ ρ hρ d C hu
  refine kpGenericFamilyFinite T F r n σ D hn S hS ι W ρ (fun i v => ?_) C hu
  obtain ⟨ψ⟩ := nonempty_unitaryAdditiveCharacter (F v)
  exact ⟨(hρ i v).2.1,ψ,kpSquareIntegrableGeneric (F v) r n (σ v) (D v) (hn v) (μ v)
    (W i v) (ρ i v) (hρ i v).1 (hρ i v).2 ψ⟩

end Langlands.KazhdanPatterson
