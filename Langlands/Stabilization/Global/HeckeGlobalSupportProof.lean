import Langlands.Stabilization.Global.HeckeGlobalSupport

/-! # Proof of global support and exhaustion from the product character comparison -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Endoscopy.Parameter Langlands.Endoscopy.Parameter.GlobalGL
open Langlands.Endoscopy.Data Langlands.Analysis.OperatorIdeals

namespace Langlands.Stabilization.Global

universe u i w v k j p d m y

namespace HeckeSystem.SimpleFamily
variable {F : Type} [Field F] [NumberField F] {K : Type} [Field K] [NumberField K]
  [Algebra F K] {A : CuspidalData.{u}} {N : ℕ} {Z : HeckeStage F}
  {E : Type i} {W : Type w} [Group W] [TopologicalSpace W]
  {L : TwistedMatrixLGroup W} {a : W → ComplexGL L.n}
  {B : HeckeSystem Z E} {P : HeckeParameter Z K A N} {C' : ℝ → B.Classes}
  (J : B.SimpleFamily P C' L a)

/-- The characters of the expansion at a label do not depend on the chosen
irreducible models: each model has the trace of the corresponding copy. -/
theorem expansion_character (t : ℝ) (c : Z.U.CA Z.D) (M M' : J.Models t c) :
    (J.expansion t c M).character = (J.expansion t c M').character := by
  funext l X
  exact ((M l).property.2.2 _).trans ((M' l).property.2.2 _).symm

/-- Isolation of the terms of the expansion at a label passes from one choice
of irreducible models to any other. -/
theorem isolates_of_models (t : ℝ) (c : Z.U.CA Z.D) (M M' : J.Models t c)
    (h : (J.expansion t c M).Isolates) : (J.expansion t c M').Isolates := by
  have hc := J.expansion_character t c M M'
  -- The index types and the coefficients of the two expansions agree by definition.
  unfold FamilySystem.PositiveExpansion.Isolates
    FamilySystem.PositiveExpansion.OrbitBlock at h ⊢
  rw [← hc]
  exact h

end HeckeSystem.SimpleFamily

/-- The preliminary comparison for a simple family: the character inputs,
the exclusion at every label off the parameter image, and support,
exhaustion, Hilbert decomposition and parameter expansions on every simple
datum. -/
theorem heckeGlobalSupport : HeckeGlobalSupportStatement.{u,i,w,v,k,j,p,d,m,y} := by
  intro hL hPre hPL hPB hC hEx F _ _ K _ _ _ A N Z _ _ E W _ _ L a B P C' J H hs hM
  -- Isolation for every choice of models at each excluded label.
  have hiso : ∀ t, 0 ≤ t → ∀ c, ¬ P.Occurs t c →
      ∀ M : J.Models t c, (J.expansion t c M).Isolates := by
    intro t ht c hc M'
    obtain ⟨M, hloc⟩ := hM t ht c hc
    have hW := (hL.weights hL.multiplicity hL.leading hL.positive J t c (H.traceable t c)).2 M
    have hB : (J.expansion t c M).Bounded := hW.2.1 (H.bounded t c (hs t ht c hc))
    exact J.isolates_of_models t c M M' ((hPB hPL (J.expansion t c M) hB).2 hloc).1
  have hInputs : J.CharacterInputs := H.characterInputs hs hiso
  refine ⟨hInputs, ?_⟩
  intro R D hR
  have hP := hPre hL J R D hR
  refine ⟨?_, ?_⟩
  · -- The trace identity off the image, then emptiness and vanishing traces.
    intro t ht c hc
    have ho : J.OffImage t c := ((hP.1 t ht).2 c hc).2
    obtain ⟨M, -⟩ := hM t ht c hc
    have h := H.empty_of_offImage t c hL.weights hL.multiplicity hL.leading hL.positive
      (hs t ht c hc) ho M (hiso t ht c hc M)
    exact ⟨ho, fun e => (h e).1, fun e => (h e).2⟩
  · -- Support and exhaustion, then the consequences for each simple datum.
    intro e G
    have hSE := hP.2 hInputs e
    have hX := hEx G D.classifies.1
    refine ⟨hSE.1, hSE.2, hX.1 hSE.2 (D.spectral 0 le_rfl e).partition, ?_⟩
    intro t ht O
    exact hX.2 hL.levels hL.descent hL.term hL.sum hC hSE.1 R t ht O

end Langlands.Stabilization.Global
