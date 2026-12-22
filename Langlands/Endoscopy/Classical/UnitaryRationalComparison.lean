import Langlands.Endoscopy.Classical.UnitaryRationalParabolics
import Langlands.Endoscopy.Classical.SplitBCRationalComparison

/-! # Classification and normalized comparison for p-adic unitary flags -/

noncomputable section
set_option maxHeartbeats 1800000
open scoped CategoryTheory.MonObj Classical Langlands.PadicField.CanonicalLocalField
namespace Langlands.Endoscopy.QuasiSplitUnitary
open CoTempered Aubert.General EvenOrthogonal.Cuts
open scoped PadicPoints

universe u v
variable {p : ℕ} [Fact p.Prime] (F E : PadicField.{u} p)
  [Algebra F.Carrier E.Carrier] [Algebra.IsQuadraticExtension F.Carrier E.Carrier]
  [IsScalarTower (Padic p) F.Carrier E.Carrier] (b : SplitBC.Family) (n : ℕ)
local notation "G" => points F E b n

theorem stabilizer_eq (c : EvenOrthogonal.Cuts n) :
    (standardFlags F E b n).stabilizer c.indices = (standardParabolic F E b c).P := by
  ext g
  rw [CoTempered.RationalRealization.StandardFlags.mem_stabilizer,
    mem_standardParabolic, forall_ends_iff]
  exact forall_congr' fun i => forall_congr' fun _ => singleLevi_flag F E b i g

/-- All rational parabolics on points are conjugates of standard flag stabilizers. -/
theorem parabolic_iff (P : Subgroup G) :
    P ∈ (parabolics F E b n).parabolic ↔ ∃ (c : EvenOrthogonal.Cuts n) (g : G),
      P = conjugateSubgroup g (standardParabolic F E b c).P := by
  refine ((standardFlags F E b n).parabolic_iff P).trans ?_
  constructor
  · rintro ⟨s, g, rfl⟩
    exact ⟨ofIndices s, g, by rw [← stabilizer_eq, indices_ofIndices]⟩
  · rintro ⟨c, g, rfl⟩
    exact ⟨c.indices, g, by rw [stabilizer_eq]⟩

/-- The maximal proper members correspond precisely to single cuts up to conjugacy. -/
theorem maximal_iff (P : Subgroup G) :
    Maximal (fun Q => Q ∈ (parabolics F E b n).parabolic ∧ Q ≠ ⊤) P ↔
      ∃ (i : Fin n) (g : G), P = conjugateSubgroup g (standardParabolic F E b (single i)).P :=
  (standardFlags F E b n).maximal_iff P

theorem rank_zero (P : Subgroup (points F E b 0))
    (hP : P ∈ (parabolics F E b 0).parabolic) : P = ⊤ := by
  obtain ⟨c, g, rfl⟩ := (parabolic_iff F E b 0 P).mp hP
  apply top_unique
  intro x _
  rw [mem_conjugateSubgroup, mem_standardParabolic, forall_ends_iff]
  exact fun i => Fin.elim0 i

/-- The rational datum in the specified block coordinates for each single cut. -/
def singleData (i : Fin n) : (singleLevi F E b i).RationalData (realization F E b n) :=
  (standardFlags F E b n).rationalData i

def singleComparison (i : Fin n) : (singleData F E b n i).Normalized.{u,v} :=
  (singleData F E b n i).normalized

/-- Normalized transport for all maximal members and coverage by rational series. -/
def normalizedComparison : (rationalParabolics F E b n).NormalizedComparison.{u,v} :=
  (rationalParabolics F E b n).normalizedComparison

end Langlands.Endoscopy.QuasiSplitUnitary
