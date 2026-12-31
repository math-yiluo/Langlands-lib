import Langlands.Endoscopy.GenericIntertwining.PadicAdjacentRegularity
import Langlands.Endoscopy.GenericIntertwining.HeightExtension

/-! # Central cocharacters and the adjacent height condition -/

noncomputable section
namespace Langlands.Endoscopy.GenericIntertwining

open ClassicalTits ClassicalWeight ArthurNormalization

universe g t w l

/-- For the unique separating Levi, centrality on the kernel of one integral
form on the split center, and extension of central combinations of block heights. -/
def ArthurNormalization.CentralWalls {G : Type g} [Group G] [TopologicalSpace G]
    {η : Type w} {ι : Type t} (std : η → Parabolic G) (M : Subgroup G)
    (H : M →* Multiplicative (ι → ℤ)) {k : Kind} {n : ℕ} {B : Type l} [Field B]
    (A : Frame k n B G) (L : Levi k n) (wt : ι → Lattice n) : Prop :=
  ∀ P ∈ parabolicsWithLevi std M, ∀ Q ∈ parabolicsWithLevi std M,
    ∀ T : Subgroup G, separatingLevis std M P Q = {T} →
      (∃ r : Lattice n, ∀ x ∈ L.splitCenter, dotProduct r x = 0 → CentralIn A T x) ∧
        P.ExtendsCentral Q H A T wt

/-- Central extension and a single linear condition on the split center
suffice for the wall hypothesis in adjacent regularity. -/
def PadicCentralWallsStatement : Prop :=
  ∀ {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] {ι : Type t} [Fintype ι] [Nonempty ι] {η : Type w}
    (std : η → Parabolic G) (M K : Subgroup G) (H : M →* Multiplicative (ι → ℤ))
    {k : Kind} {n : ℕ} {B : Type l} [Field B]
    (A : Frame k n B G) (L : Levi k n) (wt : ι → Lattice n),
    (∀ i, wt i ∈ L.splitCenter) →
    (∀ j, Jacquet.Localization.IsLimitOfCompactSubgroups (std j).N) →
    (∀ P ∈ parabolicsWithLevi std M, P.HeightData K H) →
    CentralWalls std M H A L wt → AdjacentHeightWalls std M K H A L wt

end Langlands.Endoscopy.GenericIntertwining
