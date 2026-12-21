import Langlands.Endoscopy.Weighted.PairedLaurentTransfer
import Langlands.Endoscopy.Weighted.PairedSourceModelsProof
import Langlands.Endoscopy.Weighted.EqualCharPairedTransferProof

/-! # Comparison with Laurent series on the two target diagrams -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Nonstandard GeometricLie
open scoped NNReal

attribute [local instance] LocalField.Laurent.valuativeRel
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option maxRecDepth 12000

theorem pairedLaurentTransfer.{a,x,y,b,z,t,g,u,w}
    {A : BasedDatum.{a,x,y}} {B : BasedDatum.{b,z,t}}
    {ψ : Isogeny A B} {Γ : Type g} [Group Γ] [Finite Γ] {ρ : CommonAction ψ Γ} (M : LeviPair ρ)
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {π : UnramifiedQuotient F Γ}
    {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : V ≃ₗ[ℝ] RealCocharacters A}
    (X : StableLieFamily M.levi₁ π e) (Y : StableLieFamily M.levi₂ π (e.trans (realPush ψ))) :
    PairedLaurentTransferStatement M X Y := by
  unfold PairedLaurentTransferStatement
  intro R hlt hd hX hY hA hB HA HB hK hT
  obtain ⟨hchar, hp⟩ := ComparisonFields.laurent_char (LocalField.ResidueField F)
  let : Fact (ringChar (LocalField.ResidueField F)).Prime := ⟨hp⟩
  let : CharP (LaurentSeries (LocalField.ResidueField F)) (ringChar (LocalField.ResidueField F)) := by
    rw [← hchar]
    infer_instance
  obtain ⟨U, W, hU, hW, hu, hw, -, -⟩ :=
    (pairedSourceModels M R.other (ringChar (LocalField.ResidueField F)) e X.A Y.A hd).2 hlt hA hB
  have hbound := (max_lt_iff.mp hlt).1
  obtain ⟨good, ht, ht', j, j', m, n, m', n', hj, hj', hm, he, he', hr, hs, hr', hs', hcomp⟩ :=
    equalCharPairedTransfer M R.second R.first U W X Y hbound
  have hu' := (U.withMeasures_unramified m).mpr hu
  have hw' := (W.withMeasures_unramified n).mpr hw
  obtain ⟨comp, hid⟩ := hcomp hU hW hu hw hX hY HA HB hK hK hT hT
  refine ⟨good, U.withMeasures m, W.withMeasures n, m', n', ht, ht', j, j', hU, hW, hu', hw',
    hj, hj', hm, he, he', hr, hs, hr', hs', comp, ?_, hid⟩
  intro q s hqs
  obtain ⟨p, hpq, -⟩ := hm.2.2.2.2.2 q
  obtain ⟨hjs, -, hscale⟩ := pairedAtTransfer M R.second R.first (U.withMeasures m)
    (W.withMeasures n) X Y hbound p (j p) q s (he p) hqs hpq
  exact ⟨p, hpq, hjs, (hscale hU hW hu' hw' hX hY HA HB hK hK hT hT).1⟩

end Langlands.Endoscopy.Weighted
