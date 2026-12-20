import Langlands.Endoscopy.CoTempered.JacquetOddRule

/-! # Proof of Theorem C.4.4 (1) for a Jacquet spectrum -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Packet ECR

universe w v a i o r

theorem jacquetOddRule : JacquetOddRuleStatement.{w,v,a,i,o,r} := by
  intro W _ X htop hprev (σ : X.Rep) ρ d hd m hm hodd hnone
  obtain ⟨T⟩ := htop σ ρ d hd (Multiset.count_pos.mp hm)
  have hz : X.power ρ d σ ((X.param σ).count (ρ,d)) = 0 := T.none_iff.mp hnone
  obtain ⟨P⟩ := hprev σ ρ d hd hodd hz
  refine ⟨P.τ, ?_, P.param, P.gen⟩
  change X.single ρ d σ ((X.param σ).count (ρ,d) - 1) = some P.τ
  rw [X.single_eq_some_iff, JacquetSpectrum.power, P.D.odd hodd hz, P.lower,
    Finsupp.smul_single, smul_eq_mul, mul_one]

end Langlands.Endoscopy.CoTempered
