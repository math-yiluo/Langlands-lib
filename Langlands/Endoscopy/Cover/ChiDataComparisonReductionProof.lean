import Langlands.Endoscopy.Cover.ChiDataComparisonReduction
import Langlands.Endoscopy.Cover.ChiComparisonWitness

/-! # The χ-data comparison from the statements it combines -/

noncomputable section

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped Classical CategoryTheory.MonObj

namespace Langlands.Endoscopy.Cover

open LocalDuality TransferFactor Parameter Generic

universe u v w

section Law

variable {F K : Type u} [Field F] [Field K] [Algebra F K] [TopologicalSpace F] [TopologicalSpace K]
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {I : Type v} [Fintype I]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] {i : T.toGrp ⟶ G}
  {D : CoverDatum F K T ↥(rootFinset K i)} {C : D.TitsSystem}
  {P : SplitPairing F K T I} {b : P.Base}
  {W : Type w} [Group W] [TopologicalSpace W] {q : W →ₜ* (K ≃ₐ[F] K)}
  {art : Subgroup W → W → Kˣ} {L : MatrixLGroup W} {j : SplitDual F K T →* ComplexGL L.n}
  {x : I → Multiplicative ℂ →* ComplexGL L.n} {s : W → ComplexGL L.n}
  {p : D.Gauge} {f : weilPullback (C.cocycle p) q →ₜ* L.group}

/-- The comparison law of the canonical embedding with the classical χ-data embeddings,
for fixed data, from the formulas it combines. -/
theorem chiComparisonLaw_of_laws
    (hgood : ∀ χ, IsChiDatum (characterLattice.galoisRepresentation F K T) (rootFinset K i) χ →
      IsContinuousChiDatum (characterLattice.galoisRepresentation F K T) (rootFinset K i) χ →
      D.IsChi (χ ∘ Subtype.val) ∧ D.IsContinuous (χ ∘ Subtype.val))
    (hChar : D.CharacterFormulas) (hParam : D.ParameterFormulas q art)
    (hRC : RootChiFormulas q art D P b) (hPin : PinnedProductLaw P b q L j x s D)
    (hCL : CanonicalEmbeddingLaw C P b q L j x s)
    (hZeta : ∀ M, IsOrdinaryTorusLLC (torusAction F K T) q M → D.IsInductionCompatible q art M →
      D.ZetaCompatibility q art M)
    (hf : IsCanonicalEmbedding C P b q L j x s p f) :
    ChiComparisonLaw C P b q art L j x s p f := by
  obtain ⟨hp, hfi, a, ha, hfa⟩ := hf
  obtain ⟨hR, -, hRA, hRΛ, hRχ⟩ := hRC
  obtain ⟨hne, hζz, hχp⟩ := hParam
  obtain ⟨hθex, hδex, hquot, hmul⟩ := hChar
  have hcomm : ∀ g h : SplitDual F K T, j g * j h = j h * j g := fun g h => by
    rw [← map_mul, ← map_mul]; exact congrArg j (mul_comm g h)
  have twist_exists : ∀ χ : splitCharacters F K T → Kˣ → ℂˣ, D.IsChi (χ ∘ Subtype.val) →
      D.IsContinuous (χ ∘ Subtype.val) → ∀ θ, D.HasChiCharacter (χ ∘ Subtype.val) θ →
      ∀ A : D.WeilChoice q, ∃ ξ, IsChiTwist C q art L p f χ θ A ξ := by
    intro χ hc hcc θ hθ A
    obtain ⟨φ, hφ⟩ := (hχp _ hc hcc).1 C p A
    obtain ⟨e, he, -⟩ := (hCL.2 p hp).2.1 φ
    refine ⟨f.comp (ContinuousMonoidHom.toContinuousMonoidHom e),
      hθ, hfi.comp (EquivLike.injective e), φ, hφ, ?_, e, he, fun y => rfl⟩
    intro M E hE
    obtain ⟨φ₀, hφ₀, hE₀⟩ := hE.1 p _ hc hcc θ hθ A
    rw [hE₀, parameterLift_ext _ q (fun w => (hφ₀ w).trans (hφ w).symm)]
  refine ⟨hne, ?_⟩
  intro χ hgχ
  obtain ⟨hc, hcc⟩ := hgood χ hgχ.1 hgχ.2
  have hχR : IsChiDatum (characterLattice.galoisRepresentation F K T) (pairingRootFinset P) χ := by
    rw [hR]; exact hgχ.1
  have hcR : IsContinuousChiDatum (characterLattice.galoisRepresentation F K T)
      (pairingRootFinset P) χ := by
    rw [hR]; exact hgχ.2
  obtain ⟨hWχ, hcoch⟩ := hRχ χ hχR hcR
  refine ⟨hθex _ hc hcc, fun θ hθ => ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · intro A
    obtain ⟨ξ, hξ⟩ := twist_exists χ hc hcc θ hθ A
    exact ⟨ξ, hξ, fun ξ' hξ' => IsChiTwist.unique hξ' hξ⟩
  · intro A ξ hξ
    obtain ⟨Λ, S, v₀, v₁, hch, hm⟩ := hRA A
    refine ⟨fun w => j (AnalyticDual.character _ (A.chiParameter art p (χ ∘ Subtype.val) w)) *
      a w * s w, ⟨hWχ.1, Λ, S, v₀, v₁, hch, fun w => ?_⟩, fun t w => ?_⟩
    · obtain ⟨ω, hω⟩ := ha w
      refine ⟨ω, a w, hω, ?_⟩
      dsimp only
      rw [hcoch p hp A Λ S v₀ v₁ hm w]
    · rw [IsChiTwist.apply hξ hfa]
  · rintro c ⟨-, Λ, S, v₀, v₁, hch, hc'⟩
    obtain ⟨A, hm⟩ := hRΛ Λ S v₀ v₁ hch
    obtain ⟨ξ, hξ⟩ := twist_exists χ hc hcc θ hθ A
    refine ⟨A, ξ, hξ, fun t w => ?_⟩
    obtain ⟨ω, m, hωm, hcw⟩ := hc' w
    rw [IsChiTwist.apply hξ hfa, hcw, pinnedLift_apply_eq hPin ha hωm,
      hcoch p hp A Λ S v₀ v₁ hm w]
  · intro A B ξ ξ' hξ hξ'
    obtain ⟨α, hα⟩ := (hχp _ hc hcc).2.1 p p A B
    refine ⟨AnalyticDual.character _ α, fun y => ?_⟩
    obtain ⟨t, w, rfl⟩ := exists_eq_weilPoint 1 q y
    rw [IsChiTwist.apply hξ' hfa, IsChiTwist.apply hξ hfa, hα w, D.gaugeChange_self, mul_one]
    have key := pinnedLift_conj ha w α⁻¹
    rw [map_inv, map_inv] at key
    refine Prod.ext ?_ ?_
    · simp only [Prod.fst_mul, Prod.fst_inv, map_mul]
      calc j (AnalyticDual.character _ t) * (j (AnalyticDual.character _ α) *
            j (AnalyticDual.character _ (A.chiParameter art p (χ ∘ Subtype.val) w)) *
            j (AnalyticDual.character _ (q w • α⁻¹)) * a w * s w)
          = j (AnalyticDual.character _ t) * j (AnalyticDual.character _ α) *
            j (AnalyticDual.character _ (A.chiParameter art p (χ ∘ Subtype.val) w)) *
            (j (AnalyticDual.character _ (q w • α⁻¹)) * (a w * s w)) := by group
        _ = j (AnalyticDual.character _ α) * j (AnalyticDual.character _ t) *
            j (AnalyticDual.character _ (A.chiParameter art p (χ ∘ Subtype.val) w)) *
            (a w * s w * (j (AnalyticDual.character _ α))⁻¹) := by rw [key, hcomm]
        _ = _ := by group
    · simp
  · intro χ' hgχ' θ' A ξ ξ' hξ hξ'
    obtain ⟨hc', hcc'⟩ := hgood χ' hgχ'.1 hgχ'.2
    obtain ⟨hζ, hζc⟩ := hquot _ _ hc hcc hc' hcc'
    obtain ⟨δ, hδ, hδu⟩ := hδex _ hζ hζc
    obtain ⟨z, hz⟩ := hζz _ hζ hζc A
    have hprod := mul_div_cancel (χ ∘ Subtype.val : ↥(rootFinset K i) → Kˣ → ℂˣ)
      (χ' ∘ Subtype.val)
    obtain ⟨-, -, hθmul⟩ := hmul _ _ hc hcc hζ hζc
    have hch := (hχp _ hc hcc).2.2 _ hζ hζc p A
    rw [hprod] at hch
    refine ⟨hζ, hζc, δ, z, hδ, hz, ?_, ?_, ?_⟩
    · intro M hM hIC
      obtain ⟨z', hz', hzM⟩ := hZeta M hM hIC _ hζ hζc A
      have hzz : z' = z := Subtype.ext (ContinuousMap.ext fun w => (hz' w).trans (hz w).symm)
      rw [← hzz]
      exact hδu _ hzM
    · intro y
      exact hθmul θ θ' δ hθ (by rw [hprod]; exact hξ'.1) hδ y
    · intro t w
      rw [IsChiTwist.apply hξ' hfa, IsChiTwist.apply hξ hfa, hch w, ← hz w]
      refine Prod.ext ?_ ?_
      · simp only [Prod.fst_mul, map_mul]
        calc j (AnalyticDual.character _ t) *
              (j (AnalyticDual.character _ (A.chiParameter art p (χ ∘ Subtype.val) w)) *
              j (AnalyticDual.character _ (z.val w)) * a w * s w)
            = j (AnalyticDual.character _ t) *
              (j (AnalyticDual.character _ (z.val w)) *
              j (AnalyticDual.character _ (A.chiParameter art p (χ ∘ Subtype.val) w)) *
              a w * s w) := by rw [hcomm]
          _ = j (AnalyticDual.character _ t) * j (AnalyticDual.character _ (z.val w)) *
              (j (AnalyticDual.character _ (A.chiParameter art p (χ ∘ Subtype.val) w)) *
              a w * s w) := by group
          _ = _ := by rw [hcomm]; group
      · simp

omit [TopologicalSpace F] [TopologicalSpace K] [Fintype I] in
/-- Existence of a base gauge and a canonical map from the canonical embedding law. -/
theorem exists_isCanonicalEmbedding (hCL : CanonicalEmbeddingLaw C P b q L j x s) :
    ∃ p f, IsCanonicalEmbedding C P b q L j x s p f := by
  obtain ⟨p, hp, -⟩ := hCL.1
  obtain ⟨f, hf, -⟩ := (hCL.2 p hp).1
  exact ⟨p, f, hf⟩

end Law

/-- `ChiDataComparisonStatement` follows from the seven statements it combines. -/
theorem chiDataComparisonReduction : ChiDataComparisonReductionStatement.{u, v, w} := by
  intro hAR hAC hCP hRCP hPTP hCE hGC F K _ _ _ _ _ _ _ G _ _ T i hG hi hTor hT I _ P _ hPi b W _ _ _
    q hq art L j x s D hArt hReal C
  have hCL := hCE F K G T i hG hi hT I P hPi b W q hq L j x s hReal C
  refine ⟨exists_isCanonicalEmbedding hCL, fun p f hf => ?_⟩
  have hRoots := (hAR F K G T i hG hi hT).2
  exact chiComparisonLaw_of_laws
    (fun χ h1 h2 => ⟨((hRoots χ).1).2 h1, ((hRoots χ).2).2 h2⟩)
    (hAC F K T hTor hT _ D) (hCP F K T _ D W q hq art hArt)
    (hRCP F K G T i hG hi hT I P hPi b W q hq art hArt)
    (hPTP F K G T i hG hi hT I P hPi b W q hq L j x s hReal) hCL
    (fun M hM hIC => ((hGC F K T hTor hT _ D).2 W q hq art hArt M hM hIC).1) hf

end Langlands.Endoscopy.Cover
