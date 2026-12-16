import Langlands.Ngo.Nonstandard.PairedOrderProof
import Langlands.Ngo.Nonstandard.PadicComparison
import Langlands.Ngo.GoodCharacteristicProof

/-! # Comparison of the two numerical criteria at a prime -/

open Langlands.Endoscopy.Nonstandard

namespace Langlands.Ngo.Nonstandard

/-- In the range of both height bounds the extra group condition reduces to
nondivisibility of the common monodromy order. -/
theorem pairedGoodAt {A B : BasedDatum} {ψ : Isogeny A B}
    {Γ : Type*} [Group Γ] [Finite Γ] (ρ : CommonAction ψ Γ)
    (p : ℕ) [hp : Fact p.Prime] (k : Type*) [Field k] : PairedGoodAtStatement ρ p k := by
  obtain ⟨_, hmono, hweyl⟩ := pairedOrder ρ
  have group : GroupGoodAt B ρ.second p ↔ GroupGoodAt A ρ.first p := by
    change (¬ p ∣ Nat.card B.datum.weylGroup * monodromyOrder B ρ.second) ↔
      (¬ p ∣ Nat.card A.datum.weylGroup * monodromyOrder A ρ.first)
    rw [hmono, hweyl]
  have good : ρ.GoodAt p ↔ GoodPrime ψ p ∧ GroupGoodAt A ρ.first p := by
    have lattice : GoodPrime ψ p ↔ ψ.LatticeCompatible p := padicComparison ψ p
    unfold CommonAction.GoodAt
    rw [group, and_self, ← lattice]
  refine ⟨good, ?_⟩
  intro hk
  rw [good, GoodResidueCharacteristic, hk]
  constructor
  · rintro ⟨hA, hB, hprime, hgroup⟩
    exact ⟨⟨hprime, hA, hB⟩, fun hd => hgroup (dvd_mul_of_dvd_right hd _)⟩
  · rintro ⟨⟨hprime, hA, hB⟩, hmon⟩
    have hunit := (weylOrderUnit k A.I A.X A.Y A.datum A.base hA).2
    have hW : ¬ p ∣ Nat.card A.datum.weylGroup := by
      rw [← hk, ← ringChar.spec]
      exact hunit.ne_zero
    refine ⟨hA, hB, hprime, ?_⟩
    intro hd
    exact hmon ((hp.out.dvd_mul.mp hd).resolve_left hW)

end Langlands.Ngo.Nonstandard
