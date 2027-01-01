import Langlands.Endoscopy.GenericIntertwining.SignedChambers
import Langlands.Endoscopy.GenericIntertwining.EvenNilradicalWeightsProof
import Langlands.Endoscopy.GenericIntertwining.FullOrthogonalLeviFinite
import Langlands.Endoscopy.GenericIntertwining.NormalizingFactorTransport

/-! # Signed chambers for parabolics with a fixed standard classical Levi -/

noncomputable section
namespace Langlands.Endoscopy.GenericIntertwining
open ClassicalTits ClassicalWeight Aubert.General
open EvenOrthogonal (Cuts StandardFlag)
open scoped Langlands.PadicField.CanonicalLocalField Langlands.Endoscopy.SplitBC.PadicPoints
  Langlands.Endoscopy.QuasiSplitUnitary.PadicPoints Langlands.Endoscopy.EvenOrthogonal.MatrixModel.PadicPoints

universe u v

namespace ArthurNormalization

section Transport

variable {k : Kind} {n : ℕ} {K : Type*} [Field K] {G : Type*} [Group G] [TopologicalSpace G]
    {ι : Type*}

/-- In a faithful frame every parabolic with the indicated Levi has the
standard nilradical weights in some relative signed coordinates. -/
def SignedParabolics (std : ι → Parabolic G) (A : Frame k n K G)
    (level : ι → Levi k n) (i : ι) : Prop :=
  A.Faithful ∧ ∀ Q ∈ parabolicsWithLevi std (std i).M, SignedChamber A (level i) Q.P

/-- Classify the inverse transporter and discard its right Levi factor. -/
theorem SignedParabolics.of_classifies {std : ι → Parabolic G} {A : Frame k n K G}
    {level : ι → Levi k n} {i : ι}
    (ha : A.Faithful) (hc : ∀ g h : G, g * h * g⁻¹ ∈ A.connected ↔ h ∈ A.connected)
    (hl : ∀ j, (level j).Standard)
    (hw : ∀ j, nilradicalWeights A (level j) (std j).P = positiveWeights (level j))
    (ht : ∀ j, A.Classifies (level i) (level j) (std i) (std j)) :
    SignedParabolics std A level i := by
  refine ⟨ha, ?_⟩
  rintro Q ⟨j, g, hm, hp, _⟩
  have hcarry : A.CarriesConnected (std i) (std j) g⁻¹ := by
    intro x
    rw [Subgroup.mem_inf, Subgroup.mem_inf, hc, ← hm, mem_conjugateSubgroup, inv_inv]
  obtain ⟨a, ⟨_, hrel, m, hmem, he⟩, _⟩ := (ht j g⁻¹).mp hcarry
  have hmp : m ∈ Q.P := Q.split.levi_le (Subgroup.mem_inf.mp hmem).1
  have hQ : conjugateSubgroup (g⁻¹ * m⁻¹) Q.P = (std j).P := by
    have heq : conjugateSubgroup m⁻¹ Q.P = Q.P := by
      ext x
      rw [mem_conjugateSubgroup, inv_inv, Subgroup.mul_mem_cancel_right _ (Q.P.inv_mem hmp),
        Subgroup.mul_mem_cancel_left _ hmp]
    rw [conjugateSubgroup_mul', heq, ← hp, conjugateSubgroup_inv_conjugateSubgroup]
  refine Or.inr ⟨g⁻¹ * m⁻¹, a, level j, ?_, hrel, hl j, by rw [hQ, hw]⟩
  rw [ha.2.2, he, mul_assoc, ← ha.2.2, mul_inv_cancel, ha.2.1, mul_one]

end Transport

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)

/-- Signed chambers for symplectic and split odd special orthogonal groups. -/
theorem splitBC_signedParabolics (b : SplitBC.Family) {n : ℕ} (c : Cuts n) :
    SignedParabolics (fun d => SplitBC.standardParabolic (b := b) F d)
      (BC.frame F b n) (BC.level b) c :=
  .of_classifies (BC.geometry F b n c).1.1 (by intros; simp [BC.frame])
    (fun d => (BC.geometry F b n d).1.2.1) (splitBC_nilradicalWeights F b)
    (fun d => (BC.classification F b n c d).1)

/-- Signed chambers for both parities of the quasi-split unitary group. -/
theorem unitary_signedParabolics (E : PadicField.{v} p) [Algebra F.Carrier E.Carrier]
    [Algebra.IsQuadraticExtension F.Carrier E.Carrier] (b : SplitBC.Family) {n : ℕ} (c : Cuts n) :
    SignedParabolics (QuasiSplitUnitary.standardParabolic F E b)
      (Unitary.frame F E b n) (Unitary.level b) c :=
  .of_classifies (Unitary.geometry F E b n c).1.1 (by intros; simp [Unitary.frame])
    (fun d => (Unitary.geometry F E b n d).1.2.1) (unitary_nilradicalWeights F E b)
    (fun d => (Unitary.classification F E b n c d).1)

variable {m : ℕ} {d : F.Carrierˣ} {K : Type v} [Field K] [CharZero K] [Algebra F.Carrier K]
    {ρ : K} (hρ : ρ ^ 2 = algebraMap F.Carrier K d) (s : StandardFlag m d)

/-- Signed chambers for even special orthogonal groups in splitting coordinates. -/
theorem even_signedParabolics :
    SignedParabolics (fun t => EvenOrthogonal.MatrixModel.standardParabolic F t)
      (Even.frame m d ρ hρ) (fun t => Even.level t ρ) s :=
  .of_classifies (Even.geometry F m d K ρ hρ s).1.1 (by intros; simp [Even.frame])
    (fun t => (Even.geometry F m d K ρ hρ t).1.2.1)
    (fun t => (evenNilradicalWeights F m d K ρ hρ t).1)
    (Even.classifies F m d K ρ hρ s)

/-- Signed chambers for the full even orthogonal group, using the normality
of the special orthogonal group to transport the connected Levi. -/
theorem full_signedParabolics (hf : Even.FullParabolicStatement.{u}) :
    SignedParabolics (fun t => Even.fullParabolic hf F t)
      (Even.fullFrame m d ρ hρ) (fun t => Even.fullLevel t ρ) s :=
  .of_classifies (Even.fullGeometry F m d K ρ hρ s (Even.fullParabolic hf F s) rfl).1.1
    (fun g h => conj_mem_special_iff g h)
    (fun t => (Even.fullGeometry F m d K ρ hρ t (Even.fullParabolic hf F t) rfl).1.2.1)
    (fun t => (evenNilradicalWeights F m d K ρ hρ t).2)
    (fun t => Even.fullClassifies F m d K ρ hρ s t (Even.fullParabolic hf F s)
      (Even.fullParabolic hf F t) rfl rfl)

end ArthurNormalization
end Langlands.Endoscopy.GenericIntertwining
