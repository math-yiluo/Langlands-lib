import Langlands.Shimura.PEL.HarrisShelstadRankOneOrbitalLimit

/-! # Finite order smooth profiles for the two rank-one Cartan lines -/

set_option autoImplicit false

open Filter Topology Langlands.Shimura.KottwitzReal
open scoped ContDiff

namespace Langlands.RealReductive

universe u

/-- Local form of the rank-one orbital integrals of a smooth compactly supported
family. The difference of the two elliptic branches is a function of `t²` whose
continuation to `-t²` gives the split profile. The smooth representatives need
only have a prescribed finite order. Compare Knapp (1986), §XI.3, p. 398. -/
def RankOneOrbitalProfileStatement : Prop :=
  ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (φ : E × (ℝ × ℂ) → ℂ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
    ∀ n : ℕ, ∃ A B : E × ℝ → ℂ, ContDiffAt ℝ n A 0 ∧ ContDiffAt ℝ n B 0 ∧
      ∀ᶠ p : E × ℝ in 𝓝 0, p.2 ≠ 0 →
        (p.2 • rankOneNormalizedOrbitIntegral 1 (p.2, 0) (fun z => φ (p.1, z)) =
          A p + (if 0 < p.2 then B (p.1, p.2 ^ 2) else 0)) ∧
        (|p.2| • rankOneNormalizedOrbitIntegral 1 (0, (|p.2| : ℝ)) (fun z => φ (p.1, z)) =
          B (p.1, -(p.2 ^ 2)))

end Langlands.RealReductive
