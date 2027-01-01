import Langlands.Endoscopy.GenericIntertwining.ArchimedeanLinearDirections
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanOutwardVolume

/-! # Entry normalization as a product over permutation inversions -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.LinearDirections

open Langlands.RealReductive Langlands.GeneralLinear _root_.MeasureTheory Module
  WeylLift WeylLift.CompactLabel Component PhaseCoordinate
open scoped NNReal

universe u v b

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {S V : ParabolicPair R} {n : ℕ} (T : LinearDirections S n)
  {i j k l : Fin n} (p : Equiv.Perm (Fin n))

private theorem contained (hi : i < j) (hk : k < l) (h : T.ray i j = T.ray k l) :
    i ≤ k ∧ l ≤ j := by
  have he := T.positive (Equiv.swap i j) i j hi.ne
  rw [h,T.positive _ _ _ hk.ne,Equiv.swap_apply_left,Equiv.swap_apply_right] at he
  have hf := mt he.mp hi.not_gt
  simp only [Equiv.swap_apply_def] at hf
  split_ifs at hf <;> omega

theorem positive_ray_injective (hi : i < j) (hk : k < l) (h : T.ray i j = T.ray k l) :
    i = k ∧ j = l := by
  have h₁ := T.contained hi hk h
  have h₂ := T.contained hk hi h.symm
  exact ⟨le_antisymm h₁.1 h₂.1,le_antisymm h₂.2 h₁.2⟩

theorem crossing_iff (h : i ≠ j) :
    T.ray i j ∈ (labeling S).crossings (baseLabel S) (T.label p) ↔
      (i,j) ∈ permutationInversions n p := by
  rw [(labeling S).mem_crossings,← T.at_one,mem_permutationInversions_iff]
  change (T.ray i j ∈ (T.lift 1).positiveDirections ∧
    T.ray i j ∉ (T.lift p).positiveDirections) ↔ i < j ∧ p j < p i
  rw [T.positive _ _ _ h,T.positive _ _ _ h,not_lt,le_iff_lt_or_eq]
  simp [h.symm]

theorem prod_crossings {M : Type*} [CommMonoid M] (f : Dual ℝ S.splitPart → M) :
    (∏ α ∈ (labeling S).crossings (baseLabel S) (T.label p), f α) =
      ∏ ij ∈ permutationInversions n p, f (T.ray ij.1 ij.2) := by
  symm
  refine Finset.prod_bij (fun ij _ => T.ray ij.1 ij.2) ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨i,j⟩ h
    exact (T.crossing_iff p ((mem_permutationInversions_iff n p _).mp h).1.ne).mpr h
  · rintro ⟨i,j⟩ h ⟨k,l⟩ h' e
    obtain ⟨rfl,rfl⟩ := T.positive_ray_injective ((mem_permutationInversions_iff n p _).mp h).1
      ((mem_permutationInversions_iff n p _).mp h').1 e
    rfl
  · intro α h
    have ha := ((labeling S).chamber _).subset (((labeling S).mem_crossings _ _).mp h).1
    obtain ⟨i,j,hn,rfl⟩ := T.cover _ ha
    exact ⟨(i,j),(T.crossing_iff p hn).mp h,rfl⟩

variable {J : Type*} {e : J → Dual ℝ 𝔸} (D : RootSpectrum S) (B : EntryFrame S e) (s : ℝ≥0)

/-- Contribution of an inverted pair to the multiplier for entry volume. -/
def pairFactor (i j : Fin n) (z : S.ComplexDual) : ℂ :=
  ((D.volumeScale B.bases s (T.ray i j) : ℝ) : ℂ) *
    (D.blocks (T.ray i j)).pinned (z (D.axis (T.ray i j)))

/-- Scalar in entry coordinates for a complete linear flag. -/
def inversionMultiplier (z : S.ComplexDual) : ℂ :=
  ∏ ij ∈ permutationInversions n p, T.pairFactor D B s ij.1 ij.2 z

theorem entryCorrection_eq :
    D.entryCorrection B s (T.label p) =
      ∏ ij ∈ permutationInversions n p, D.volumeScale B.bases s (T.ray ij.1 ij.2) :=
  T.prod_crossings p _

variable {D s} {a : ℝˣ}

theorem entryMultiplier_eq (h : D.RealTrace a (groundScale a) (groundScale_pos a) (T.label p)) :
    D.entryMultiplier B s a (T.label p) = T.inversionMultiplier p D B s := by
  funext z
  rw [RootSpectrum.entryMultiplier,h.groundProduct_eq,RootSpectrum.pinnedProduct,
    T.entryCorrection_eq,T.prod_crossings,inversionMultiplier]
  simp only [pairFactor,RootSpectrum.pinnedFactor,Pi.one_apply,Units.val_one,one_mul,
    NNReal.coe_prod,Complex.ofReal_prod,Finset.prod_mul_distrib]

private local instance (w : WeylLift S V) : MeasurableSpace w.domain := borel _
private local instance (w : WeylLift S V) : BorelSpace w.domain := ⟨rfl⟩

variable [MeasurableSpace G] [BorelSpace G] {π : HilbertRepresentation.{v,b} S.leviSubgroup}
  {t : S.ComplexDual} {A A' : (T.label p).lift.Operator (onZero π) t}

theorem inversion_value_iff (q : PositionedComparison π t a (T.label p) A)
    (d : D.Detected (onZero π) a) (hi : (onZero π).IsIrreducible) (hu : (onZero π).IsUnitary)
    (hs : s ≠ 0) (hm : (T.lift p).MovesEntries e e) {I : (T.label p).lift.IntegralData}
    (hI : I.Matches (B.volume s (T.lift p)) (T.inversionMultiplier p D B s)) :
    I.HasValue (onZero π) t A' ↔ A' = A := by
  rw [← T.entryMultiplier_eq p B (d.realTrace (T.label p))] at hI
  exact q.entry_value_iff d hi hu B B hs hm hI

end Langlands.Endoscopy.GenericIntertwining.SmoothModel.LinearDirections
