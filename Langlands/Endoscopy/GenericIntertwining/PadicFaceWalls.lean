import Langlands.Endoscopy.GenericIntertwining.AdjacentFace
import Langlands.Endoscopy.GenericIntertwining.IntegralDescent
import Langlands.Endoscopy.GenericIntertwining.PadicAdjacentRegularity

/-! # Adjacent height walls from integral common faces -/

noncomputable section
namespace Langlands.Endoscopy.GenericIntertwining
open ClassicalTits ArthurNormalization

universe g t w l

/-- Integral common faces and generation by compact subgroups and torus points
suffice to obtain the wall condition for the height and the two scalar factors. -/
def PadicFaceWallsStatement : Prop :=
  ∀ {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] {ι : Type t} [Fintype ι] [Nonempty ι]
    {η : Type w} (std : η → Parabolic G) (M K : Subgroup G) (H : M →* Multiplicative (ι → ℤ))
    {k : Kind} {n : ℕ} {B : Type l} [Field B] [TopologicalSpace B] [IsTopologicalRing B] [T1Space B]
    (A : Frame k n B G) (L : Levi k n) (wt : ι → Lattice n)
    (ν : Bˣ →* Multiplicative ℤ) (ϖ : Bˣ) (q qF : ℝ) (e : ℕ),
    A.Faithful → Continuous A.read → Continuous H → Continuous ν → (ν ϖ).toAdd ≠ 0 →
    1 < qF → q = qF ^ e → e ≠ 0 → ExponentsMatch A L H q qF ϖ wt →
    TorusGeneration A L M ϖ → (∀ j, Jacquet.Localization.IsLimitOfCompactSubgroups (std j).N) →
    (∀ P ∈ parabolicsWithLevi std M, P.HeightData K H) →
    AdjacentFaces std M A L → AdjacentHeightWalls std M K H A L wt

end Langlands.Endoscopy.GenericIntertwining
