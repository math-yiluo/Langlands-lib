import Langlands.Endoscopy.Classical.SymplecticRationalParabolics
import Langlands.Endoscopy.Classical.OddOrthogonalParabolics
import Langlands.Endoscopy.CoTempered.FlagParabolicClassification
import Langlands.Endoscopy.CoTempered.ClassicalNormalizedComparison

/-! # Flag classification and normalized comparison for types B and C -/

noncomputable section
set_option maxHeartbeats 1800000
open scoped CategoryTheory.MonObj Classical Langlands.PadicField.CanonicalLocalField
namespace Langlands.Endoscopy
open CoTempered Aubert.General
universe u v

namespace CoTempered.RationalRealization.StandardFlags

/-- Supply the rational data directly in the specified flag coordinates. -/
def rationalData {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {G : Type u} [Group G] [TopologicalSpace G]
    {D : RationalRealization F G} {E : Type u} [Field E] [TopologicalSpace E] [Algebra F E]
    {Idx : Type v} [Fintype Idx] (B : D.StandardFlags E Idx) (i : Idx) :
    (B.L i).RationalData D := by
  have e (y : D.chart.X) : D.conjugated 1 y = D.equiv y := by
    change D.equiv (1 * y * 1⁻¹) = _
    rw [one_mul, inv_one, mul_one]
  apply Classical.choice
  apply (B.model i).nonempty_rationalData (B.face i) (B.isCoatom i) 1
  · intro y
    rw [e]
    exact (B.atFace i).pointP y
  · intro y
    rw [e]
    exact (B.atFace i).pointM y
  · intro y
    rw [e]
    exact (B.atFace i).pointU y

end CoTempered.RationalRealization.StandardFlags

namespace EvenOrthogonal.Cuts
variable {n : ℕ}

def ofIndices (s : Set (Fin n)) : Cuts n where
  ends := s.toFinset.image fun i => i.val + 1
  bounds k hk := by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hk
    exact ⟨Nat.succ_pos _, i.isLt⟩

def indices (c : Cuts n) : Set (Fin n) := {i | i.val + 1 ∈ c.ends}

theorem indices_ofIndices (s : Set (Fin n)) : (ofIndices s).indices = s := by
  ext i
  simp [indices, ofIndices, Fin.val_inj]

theorem forall_ends_iff (c : Cuts n) (f : ℕ → Prop) :
    (∀ k ∈ c.ends, f k) ↔ ∀ i ∈ c.indices, f (i.val + 1) := by
  refine ⟨fun h i hi => h _ hi, ?_⟩
  intro h k hk
  have hb := c.bounds k hk
  obtain _ | k := k
  · omega
  exact h ⟨k, hb.2⟩ hk

end EvenOrthogonal.Cuts

namespace SplitBC
open EvenOrthogonal.Cuts
open scoped PadicPoints
variable {p : ℕ} [Fact p.Prime] (K : PadicField.{u} p) (b : Family) (n : ℕ)
local notation "𝕂" => K.Carrier
local notation "G" => points b n 𝕂

/-- Uniform notation for the two connected charts on matrix points. -/
def rationalChartPoints : RationalRealization 𝕂 G := by
  cases b
  · exact Symplectic.realization K n
  · exact OddOrthogonal.realization K n

def rationalFlags : (rationalChartPoints K b n).StandardFlags 𝕂 (Fin n) := by
  cases b
  · exact Symplectic.standardFlags K n
  · exact OddOrthogonal.standardFlags K n

def rationalSystem : ClassicalParabolics 𝕂 G := (rationalFlags K b n).coatomModels.system

theorem rationalSystem_sp : rationalSystem K .sp n = Symplectic.parabolics K n := rfl

theorem rationalSystem_oddSO : rationalSystem K .oddSO n = OddOrthogonal.parabolics K n := rfl

theorem rationalFlags_P (i : Fin n) :
    (rationalFlags K b n).P i = (standardParabolic (b := b) K (single i)).P := by
  cases b <;> rfl

theorem stabilizer_eq (c : EvenOrthogonal.Cuts n) :
    (rationalFlags K b n).stabilizer c.indices = (standardParabolic (b := b) K c).P := by
  ext g
  rw [CoTempered.RationalRealization.StandardFlags.mem_stabilizer,
    flagStabilizerStatement, forall_ends_iff]
  simp only [rationalFlags_P, singleLevi_flag]

theorem parabolic_iff (P : Subgroup G) :
    P ∈ (rationalSystem K b n).parabolic ↔ ∃ (c : EvenOrthogonal.Cuts n) (g : G),
      P = conjugateSubgroup g (standardParabolic (b := b) K c).P := by
  refine ((rationalFlags K b n).parabolic_iff P).trans ?_
  constructor
  · rintro ⟨s, g, rfl⟩
    exact ⟨ofIndices s, g, by rw [← stabilizer_eq, indices_ofIndices]⟩
  · rintro ⟨c, g, rfl⟩
    exact ⟨c.indices, g, by rw [stabilizer_eq]⟩

theorem maximal_iff (P : Subgroup G) :
    Maximal (fun Q => Q ∈ (rationalSystem K b n).parabolic ∧ Q ≠ ⊤) P ↔
      ∃ (i : Fin n) (g : G), P = conjugateSubgroup g (standardParabolic (b := b) K (single i)).P := by
  refine ((rationalFlags K b n).maximal_iff P).trans ?_
  simp only [rationalFlags_P]

/-- Rational coordinates without any choice of a conjugate flag or of its dimension. -/
def singleData (i : Fin n) : (singleLevi K b i).RationalData (rationalChartPoints K b n) := by
  cases b
  · exact (Symplectic.standardFlags K n).rationalData i
  · exact (OddOrthogonal.standardFlags K n).rationalData i

def singleComparison (i : Fin n) : (singleData K b n i).Normalized.{u,v} :=
  (singleData K b n i).normalized

def rationalParabolics : (rationalSystem K b n).RationalRealization 𝕂 :=
  (rationalFlags K b n).coatomModels.realization

/-- The normalized comparison on all maximal proper parabolics, and rational series coverage. -/
def normalizedComparison : (rationalParabolics K b n).NormalizedComparison.{u,v} :=
  (rationalParabolics K b n).normalizedComparison

end SplitBC
end Langlands.Endoscopy
