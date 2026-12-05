import Langlands.Covering.KazhdanPatterson.KPSegmentCasselmanCutAssembly
import Langlands.Covering.KazhdanPatterson.KPSegmentEssentialSquareIntegrabilityStatement
import Langlands.Covering.KazhdanPatterson.KPSegmentInducingData
import Langlands.Covering.KazhdanPatterson.KPSegmentJacquetStatement

/-! # Essential square-integrability from the segment Jacquet formulas -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape)
open MeasureTheory (Measure)
open NormalizedTwoCocycle.Extension (inl projection)
open Langlands.Classification (IsIrreducibleSocle IsIrreducibleHead)

attribute [local instance] trivialCoefficientAction

universe u

section Formulas

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ} (hn : (n : F) ≠ 0) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
  (K : ∀ s : ℕ, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F))
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
  (D : ∀ s : ℕ, LocalSplitData (projection ((K s).pointwiseMul (determinantTwist H c))))
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))

/-- The constituent formulas, the vanishing and terminal-first Jacquet formulas
of a segment and the covered Casselman criterion make every head of the
segment essentially square-integrable modulo the centre. The inducing tensors
and block comparisons are supplied for all segments. -/
theorem kpSegmentHead_essentiallySquareIntegrable_of_segmentFormulas
    (hcriterion : KPCasselmanSufficiencyStatement.{u, u})
    (compare : ∀ (s : ℕ), 0 < s → ∀ B : BlockShape s,
      NormalizedTwoCocycle.MapData (blockLeviCocycle B (fun i => K (B.size i)) H c)
        ((K s).pointwiseMul (determinantTwist H c)) (MonoidHom.id (rootsOfUnity n F))
        (B.leviEmbedding F))
    (hind : ∀ Δ : KPSegment.{u, u, u} (fun s => (K s).pointwiseMul (determinantTwist H c)) D ε,
      (letI := (D Δ.rank).topology; Δ.base.obj.IsIrreducible) →
      ∀ m : NormalizedTwoCocycle.MapData
          (blockLeviCocycle Δ.shape (fun i => K (Δ.shape.size i)) H c)
          ((K Δ.degree).pointwiseMul (determinantTwist H c))
          (MonoidHom.id (rootsOfUnity n F)) (Δ.shape.leviEmbedding F),
        letI := (D Δ.degree).topology
        ∃ (ω : Subgroup.center ((K Δ.degree).pointwiseMul (determinantTwist H c)).Extension →* ℂˣ)
          (τ : GenuineSmoothRep.{u, u, u}
            (leviPreimageCoefficientInclusion Δ.shape
              ((K Δ.degree).pointwiseMul (determinantTwist H c))) ε),
          IsGenuineMetaplecticTensorProduct Δ.shape n
            ((K Δ.degree).pointwiseMul (determinantTwist H c)) hn (D Δ.degree) ε
            (fun i => K (Δ.shape.size i)) H c m hA (fun i => D (Δ.shape.size i))
            Δ.length_pos Δ.factors ω τ)
    (hconst : ∀ Δ : KPSegment.{u, u, u} (fun s => (K s).pointwiseMul (determinantTwist H c)) D ε,
      (letI := (D Δ.rank).topology; Δ.base.obj.IsIrreducible) →
      (letI := (D Δ.rank).topology;
        IsKPQuasicuspidal ((K Δ.rank).pointwiseMul (determinantTwist H c)) (D Δ.rank) hn
          Δ.base.obj.representation) →
      IsKPReducibilityExponent hn hA K H c D ε Δ.rank_pos Δ.base Δ.exponent →
      ∀ (m : NormalizedTwoCocycle.MapData
          (blockLeviCocycle Δ.shape (fun i => K (Δ.shape.size i)) H c)
          ((K Δ.degree).pointwiseMul (determinantTwist H c)) (MonoidHom.id (rootsOfUnity n F))
          (Δ.shape.leviEmbedding F))
        (ω : Subgroup.center ((K Δ.degree).pointwiseMul (determinantTwist H c)).Extension →* ℂˣ)
        (τ τ' : letI := (D Δ.degree).topology;
          GenuineSmoothRep.{u, u, u}
            (leviPreimageCoefficientInclusion Δ.shape
              ((K Δ.degree).pointwiseMul (determinantTwist H c))) ε),
        IsGenuineMetaplecticTensorProduct Δ.shape n
          ((K Δ.degree).pointwiseMul (determinantTwist H c)) hn (D Δ.degree) ε
          (fun i => K (Δ.shape.size i)) H c m hA (fun i => D (Δ.shape.size i)) Δ.length_pos
          Δ.factors ω τ →
        IsGenuineMetaplecticTensorProduct Δ.shape n
          ((K Δ.degree).pointwiseMul (determinantTwist H c)) hn (D Δ.degree) ε
          (fun i => K (Δ.shape.size i)) H c m hA (fun i => D (Δ.shape.size i)) Δ.length_pos
          Δ.factorsDown ω τ' →
        letI := (D Δ.degree).topology;
        let P := (kpNormalizedInduction ((K Δ.degree).pointwiseMul (determinantTwist H c))
          (D Δ.degree) hn ε Δ.shape).obj τ
        let P' := (kpNormalizedInduction ((K Δ.degree).pointwiseMul (determinantTwist H c))
          (D Δ.degree) hn ε Δ.shape).obj τ'
        (∃ Z : GenuineSmoothRep.{u, u, u}
            (inl ((K Δ.degree).pointwiseMul (determinantTwist H c))) ε,
          IsIrreducibleSocle P.obj.representation Z.obj.representation ∧
            HasJordanHolderMultiplicity P.obj.obj Z.obj.obj 1 ∧
            IsIrreducibleHead P'.obj.representation Z.obj.representation) ∧
        (∃ L : GenuineSmoothRep.{u, u, u}
            (inl ((K Δ.degree).pointwiseMul (determinantTwist H c))) ε,
          IsIrreducibleHead P.obj.representation L.obj.representation ∧
            HasJordanHolderMultiplicity P.obj.obj L.obj.obj 1 ∧
            IsIrreducibleSocle P'.obj.representation L.obj.representation))
    (Δ : KPSegment.{u, u, u} (fun s => (K s).pointwiseMul (determinantTwist H c)) D ε)
    (hirr : letI := (D Δ.rank).topology; Δ.base.obj.IsIrreducible)
    (hcusp : letI := (D Δ.rank).topology;
      IsKPQuasicuspidal ((K Δ.rank).pointwiseMul (determinantTwist H c)) (D Δ.rank) hn
        Δ.base.obj.representation)
    (hexp : IsKPReducibilityExponent hn hA K H c D ε Δ.rank_pos Δ.base Δ.exponent)
    (hnondvd : ∀ (ω : Subgroup.center ((K Δ.degree).pointwiseMul (determinantTwist H c)).Extension →* ℂˣ)
      (Z L : letI := (D Δ.degree).topology;
        GenuineSmoothRep.{u, u, u} (inl ((K Δ.degree).pointwiseMul (determinantTwist H c))) ε),
      IsKPSegmentSocle hn hA K H c D ε Δ ω Z →
      IsKPSegmentHead hn hA K H c D ε Δ ω L →
      ∀ (l : ℕ) (hl : 0 < l) (hld : l < Δ.degree), ¬ Δ.rank ∣ l →
        letI := (D Δ.degree).topology;
        Subsingleton ((kpNormalizedJacquet ((K Δ.degree).pointwiseMul (determinantTwist H c))
            (D Δ.degree) hn ε
            (BlockShape.ofPair l (Δ.degree - l) hl (Nat.sub_pos_of_lt hld)
              (Nat.add_sub_cancel' hld.le))).obj Z).obj ∧
          Subsingleton ((kpNormalizedJacquet ((K Δ.degree).pointwiseMul (determinantTwist H c))
            (D Δ.degree) hn ε
            (BlockShape.ofPair l (Δ.degree - l) hl (Nat.sub_pos_of_lt hld)
              (Nat.add_sub_cancel' hld.le))).obj L).obj)
    (hterminal : ∀ (ω : Subgroup.center ((K Δ.degree).pointwiseMul (determinantTwist H c)).Extension →* ℂˣ)
      (Z L : letI := (D Δ.degree).topology;
        GenuineSmoothRep.{u, u, u} (inl ((K Δ.degree).pointwiseMul (determinantTwist H c))) ε),
      IsKPSegmentSocle hn hA K H c D ε Δ ω Z →
      IsKPSegmentHead hn hA K H c D ε Δ ω L →
      ∀ (q : ℕ) (hq : 0 < q) (hqm : q < Δ.length)
        (ω₁ : Subgroup.center
          ((K (Δ.terminal q hqm).degree).pointwiseMul (determinantTwist H c)).Extension →* ℂˣ)
        (ω₂ : Subgroup.center
          ((K (Δ.initial q hq).degree).pointwiseMul (determinantTwist H c)).Extension →* ℂˣ)
        (L₁ : letI := (D (Δ.terminal q hqm).degree).topology;
          GenuineSmoothRep.{u, u, u}
            (inl ((K (Δ.terminal q hqm).degree).pointwiseMul (determinantTwist H c))) ε)
        (L₂ : letI := (D (Δ.initial q hq).degree).topology;
          GenuineSmoothRep.{u, u, u}
            (inl ((K (Δ.initial q hq).degree).pointwiseMul (determinantTwist H c))) ε),
        IsKPSegmentHead hn hA K H c D ε (Δ.terminal q hqm) ω₁ L₁ →
        IsKPSegmentHead hn hA K H c D ε (Δ.initial q hq) ω₂ L₂ →
        ∀ m : NormalizedTwoCocycle.MapData
            (blockLeviCocycle (Δ.terminalSplitShape q hq hqm)
              (fun i => K ((Δ.terminalSplitShape q hq hqm).size i)) H c)
            ((K Δ.degree).pointwiseMul (determinantTwist H c)) (MonoidHom.id (rootsOfUnity n F))
            ((Δ.terminalSplitShape q hq hqm).leviEmbedding F),
          IsGenuineMetaplecticTensorProduct (Δ.terminalSplitShape q hq hqm) n
            ((K Δ.degree).pointwiseMul (determinantTwist H c)) hn
            (D Δ.degree) ε (fun i => K ((Δ.terminalSplitShape q hq hqm).size i)) H c m hA
            (fun i => D ((Δ.terminalSplitShape q hq hqm).size i)) Nat.zero_lt_two
            (blockPairFamily (T := fun s => letI := (D s).topology;
                GenuineSmoothRep.{u, u, u} (inl ((K s).pointwiseMul (determinantTwist H c))) ε)
              (Δ.terminal q hqm).degree_pos (Δ.initial q hq).degree_pos
              ((Nat.add_comm _ _).trans (Δ.initial_degree_add_terminal_degree q hq hqm)) L₁ L₂)
            ω
            (letI := (D Δ.degree).topology;
              (kpNormalizedJacquet ((K Δ.degree).pointwiseMul (determinantTwist H c))
                (D Δ.degree) hn ε (Δ.terminalSplitShape q hq hqm)).obj L)) :
    letI := (D Δ.degree).topology
    letI := (D Δ.degree).isTopologicalGroup
    let Q := ((K Δ.degree).pointwiseMul (determinantTwist H c)).Extension ⧸
      Subgroup.center ((K Δ.degree).pointwiseMul (determinantTwist H c)).Extension
    letI : MeasurableSpace Q := borel Q
    letI : BorelSpace Q := ⟨rfl⟩
    ∀ (μ : Measure Q) [Measure.IsHaarMeasure μ]
      (ω : Subgroup.center ((K Δ.degree).pointwiseMul (determinantTwist H c)).Extension →* ℂˣ)
      (L : KPGenuineSmoothRep.{u, u} ((K Δ.degree).pointwiseMul (determinantTwist H c))
        (D Δ.degree).topology ε),
      IsKPSegmentHead hn hA K H c D ε Δ ω L →
        L.obj.IsEssentiallySquareIntegrableModuloCenter μ := by
  let σ := (K Δ.degree).pointwiseMul (determinantTwist H c)
  let : TopologicalSpace σ.Extension := (D Δ.degree).topology
  let : IsTopologicalGroup σ.Extension := (D Δ.degree).isTopologicalGroup
  let Q := σ.Extension ⧸ Subgroup.center σ.Extension
  let : MeasurableSpace Q := borel Q
  let : BorelSpace Q := ⟨rfl⟩
  change ∀ (μ : Measure Q) [Measure.IsHaarMeasure μ]
    (ω : Subgroup.center σ.Extension →* ℂˣ)
    (L : KPGenuineSmoothRep.{u, u} σ (D Δ.degree).topology ε),
      IsKPSegmentHead hn hA K H c D ε Δ ω L → L.obj.IsEssentiallySquareIntegrableModuloCenter μ
  intro μ hμ ω L hL
  let : μ.IsHaarMeasure := hμ
  obtain ⟨Z, hZ⟩ := IsKPSegmentHead.exists_kpSegmentSocle hn hA K H c D ε Δ ω
    (fun m τ τ' h h' => by
      obtain ⟨⟨Z, hZ, -, -⟩, -⟩ := hconst Δ hirr hcusp hexp m ω τ τ' h h'
      exact ⟨Z, hZ⟩) L hL
  have hzero : ∀ (i : Fin (Δ.degree - 1)), ¬ Δ.rank ∣ i.val + 1 →
      Subsingleton ((kpNormalizedJacquet σ (D Δ.degree) hn ε
        (kpMaximalJacquetShape Δ.degree i)).obj L).obj :=
    fun i h => (hnondvd ω Z L hZ hL (i.val + 1) (Nat.succ_pos _)
      (by have := i.isLt; omega) h).2
  have hhead (δ : KPSegment.{u, u, u} (fun s => (K s).pointwiseMul (determinantTwist H c)) D ε)
      (hirrδ : letI := (D δ.rank).topology; δ.base.obj.IsIrreducible)
      (hcuspδ : letI := (D δ.rank).topology;
        IsKPQuasicuspidal ((K δ.rank).pointwiseMul (determinantTwist H c)) (D δ.rank) hn
          δ.base.obj.representation)
      (hexpδ : IsKPReducibilityExponent hn hA K H c D ε δ.rank_pos δ.base δ.exponent) :
      letI := (D δ.degree).topology
      ∃ (ω' : Subgroup.center ((K δ.degree).pointwiseMul (determinantTwist H c)).Extension →* ℂˣ)
        (L' : GenuineSmoothRep.{u, u, u}
          (inl ((K δ.degree).pointwiseMul (determinantTwist H c))) ε),
        IsKPSegmentHead hn hA K H c D ε δ ω' L' :=
    exists_kpSegmentHead_of_inducingTensor hn hA K H c D ε δ
      (compare δ.degree δ.degree_pos δ.shape)
      (fun ω' τ τ' h h' => by
        obtain ⟨-, ⟨L', hL', -, -⟩⟩ := hconst δ hirrδ hcuspδ hexpδ _ ω' τ τ' h h'
        exact ⟨L', hL'⟩)
      (hind δ hirrδ _)
  have hcuts (q : ℕ) (hq : 0 < q) (hqm : q < Δ.length) :
      IsKPTerminalSplitJacquetTensor hn hA K H c D ε Δ ω L q hq hqm := by
    obtain ⟨ω₁, L₁, hL₁⟩ := hhead (Δ.terminal q hqm) hirr hcusp hexp
    obtain ⟨ω₂, L₂, hL₂⟩ := hhead (Δ.initial q hq) hirr hcusp hexp
    exact ⟨compare Δ.degree Δ.degree_pos (Δ.terminalSplitShape q hq hqm), ω₁, ω₂, L₁, L₂,
      hL₁, hL₂, hterminal ω Z L hZ hL q hq hqm ω₁ ω₂ L₁ L₂ hL₁ hL₂ _⟩
  have hspec := IsKPSegmentHead.hasStrictUnitaryKPJacquetSpectra_of_orderedCuts hn hA K H c D ε
    Δ ω L hL hirr hexp.1 hzero hcuts
  exact IsKPSegmentHead.essentiallySquareIntegrableModuloCenter_of_maximalJacquet
    hn hA K H c D ε hL hcriterion hspec μ

end Formulas

/-- The ordered Jacquet formulas, the constituent formulas, existence of
metaplectic tensor products and the covered sufficiency criterion give the
segment square-integrability assertion. -/
theorem kpSegmentEssentialSquareIntegrability_of_formulas
    (hcriterion : KPCasselmanSufficiencyStatement.{u, u})
    (hJacquet : KPSegmentJacquetStatement.{u})
    (hconst : KPSegmentSocleHeadStatement.{u})
    (htensor : KPMetaplecticTensorProductStatement.{u}) :
    KPSegmentEssentialSquareIntegrabilityStatement.{u} := by
  intro F _ _ _ _ n _ hζ hn hA H hH c hc ψ hψ K _ D ε Δ
  have hskew := kpHilbertPairing_mul_swap hζ H hH
  exact kpSegmentHead_essentiallySquareIntegrable_of_segmentFormulas hn hA K H c D ε hcriterion
    (fun s hs B => blsBlockMapData_of_finiteCoefficients hs B (fun i => hc _) (hc s)
      (fun i => ψ _) (ψ s) n hn hA H c hskew (fun i => hψ _) (hψ s))
    (fun δ hδ m => exists_kpSegmentInducingTensor hζ hn hA H hH c hc ψ hψ K (fun _ => rfl) D ε
      htensor δ hδ m)
    (hconst F n hζ hn hA H hH c hc ψ hψ D ε)
    Δ.val Δ.property.1.1 Δ.property.1.2 Δ.property.2
    (fun ω Z L hZ hL => (hJacquet F n hζ hn hA H hH c hc ψ hψ D ε Δ.val Δ.property.1.1
      Δ.property.1.2 Δ.property.2 ω Z L hZ hL).2.1)
    (fun ω Z L hZ hL => (hJacquet F n hζ hn hA H hH c hc ψ hψ D ε Δ.val Δ.property.1.1
      Δ.property.1.2 Δ.property.2 ω Z L hZ hL).2.2.2)

end Langlands.KazhdanPatterson
