import Langlands.Endoscopy.Nonstandard.FullLeviTransferAllMeasures
import Langlands.Endoscopy.Nonstandard.FullLeviTransferProof

/-! # Transfer at the full Levi pair for all centralizer measures: proof -/

noncomputable section

open Langlands.Endoscopy.Weighted

attribute [local instance] Langlands.LocalField.Laurent.valuativeRel

set_option backward.isDefEq.respectTransparency false

namespace Langlands.Endoscopy.Nonstandard.PrescribedDiagrams.AllMeasures

open FullLeviTransferProof in
/-- The paired identity at the full Levi pair over a local field `F` follows from the
Laurent series identity, for every choice of centralizer measures, for one pair of Laurent
families with the induced diagrams of the given families, over a finite field with as many
elements as the residue field of `F`. -/
theorem fullLeviTransfer : FullLeviTransferStatement := by
  intro N A B ψ Γ _ _ ρ M k _ _ F _ _ _ _ π h₁ h₂ hres hA hB h2 hg hc hΓ H hL V _ _ _ e U W
    hU hW he b c hbc
  obtain ⟨hchar, hp⟩ := ComparisonFields.laurent_char k
  let : Fact (ringChar k).Prime := ⟨hp⟩
  let : CharP (LaurentSeries k) (ringChar k) := by
    rw [← hchar]
    infer_instance
  obtain ⟨⟨R⟩, good, ht⟩ := rankUniformTransfer.{0,0,0,0,0,0,0,0,0,0,0} M N k π
    (LaurentSeries k) hres (LocalField.Laurent.residueCardinality_eq k) hA hB h2 hg hc
  obtain ⟨hu, hu', j, j', hj, -, hm, hfam⟩ := ht R
  obtain ⟨X, Y, hX, hY, hXu, hYu, hid⟩ := hL R.other U.A W.A (ringChar k) good hΓ he
  obtain ⟨m, n, mx, ny, -, hpair, -, -, -, -, hs, -, hcross⟩ := hfam U W X Y
  have hreg := (hid mx ny).regular good he
    ((X.withMeasures_unramified mx).mpr hXu) ((Y.withMeasures_unramified ny).mpr hYu)
    ToralIntegral.toralIntegralStatement j' hm.2.1 (fun q => hpair q.val)
  have hjb : j b = c := hbc.graph hj
  obtain ⟨a, -, scale⟩ := hs
  obtain ⟨hU', hW'⟩ := scale b fun _ => by rw [hjb]; exact hbc
  obtain ⟨z, hbz, -⟩ := hm.2.2.2.2.1 b
  obtain ⟨hx, hy⟩ := hcross hX.symm hY.symm hU hW hXu hYu H H b z hbz
  rw [← hjb, hU', hW', hx, hy, hreg z, coefficient_eq_one M h₁ h₂, Rat.cast_one, one_mul]

end Langlands.Endoscopy.Nonstandard.PrescribedDiagrams.AllMeasures
