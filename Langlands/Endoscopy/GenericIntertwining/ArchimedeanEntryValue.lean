import Langlands.Endoscopy.GenericIntertwining.ArchimedeanEntryProduct
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanUpperComparison
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanLinearVolume

/-! # Regular values for the explicit diagonal inversion products -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining

open Langlands.RealReductive Langlands.Shimura _root_.MeasureTheory Module
  Langlands.LocalFactor Langlands.LocalFactor.Archimedean ArchimedeanFactors
  SmoothModel SmoothModel.WeylLift SmoothModel.WeylLift.CompactLabel SmoothModel.Component
open scoped NNReal

universe u v b

namespace SmoothModel.LinearDirections

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {S V : ParabolicPair R} {n : ℕ} (T : LinearDirections S n) (p : Equiv.Perm (Fin n))
  {J : Type*} {e : J → Dual ℝ 𝔸} (B : EntryFrame S e)

private local instance (w : WeylLift S V) : MeasurableSpace w.domain := borel _
private local instance (w : WeylLift S V) : BorelSpace w.domain := ⟨rfl⟩


/-- Integral data exist with exactly this entry measure and multiplier. All data
matching this normalization have the stated operator as their sole regular value. -/
structure EntryValue (s : ℝ≥0) (f : S.ComplexDual → ℂ) (π : HilbertRepresentation.{v,b} S.leviSubgroup)
    (t : S.ComplexDual) (A : (T.lift p).Operator (onZero π) t) : Prop where
  data : ∃ I : (T.lift p).IntegralData, I.measure = B.volume s (T.lift p) ∧ I.scalar = f
  value : ∀ I : (T.lift p).IntegralData, I.Matches (B.volume s (T.lift p)) f →
    ∀ A', I.HasValue (onZero π) t A' ↔ A' = A

variable {s : ℝ≥0} {f : S.ComplexDual → ℂ} {π : HilbertRepresentation.{v,b} S.leviSubgroup}
  {t : S.ComplexDual} {A : (T.lift p).Operator (onZero π) t} {a : ℝˣ}

theorem EntryValue.exists_integral {T : LinearDirections S n} {p : Equiv.Perm (Fin n)}
    {B : EntryFrame S e} {A : (T.lift p).Operator (onZero π) t} (h : T.EntryValue p B s f π t A) :
    ∃ I : (T.lift p).IntegralData, I.measure = B.volume s (T.lift p) ∧ I.scalar = f ∧
      I.HasValue (onZero π) t A := by
  obtain ⟨I,hμ,hf⟩ := h.data
  exact ⟨I,hμ,hf,(h.value I (by rw [← hμ,← hf]; exact I.matches_self) A).mpr rfl⟩

variable [MeasurableSpace G] [BorelSpace G]

theorem entryValue_of_inversions (q : PositionedComparison π t a (T.label p) A)
    (hi : (onZero π).IsIrreducible) (hu : (onZero π).IsUnitary)
    (hs : s ≠ 0) (hm : (T.lift p).MovesEntries e e)
    (hf : ∀ D : RootSpectrum S, D.Detected (onZero π) a → T.inversionMultiplier p D B s = f) :
    T.EntryValue p B s f π t A := by
  obtain ⟨U,χ,r,C⟩ := q.positions
  obtain ⟨μ,hμ⟩ := C.base.exists_haar
  obtain ⟨D,d⟩ := (q.at_positions C μ hμ).exists_spectrum
  have τ := d.realTrace (T.label p)
  rw [← hf D d]
  refine ⟨⟨τ.entryData B B hs,rfl,T.entryMultiplier_eq p B τ⟩,?_⟩
  intro I hI A'
  exact T.inversion_value_iff p B q d hi hu hs hm hI

end SmoothModel.LinearDirections

namespace ClassicalForm

open MatrixFrame RootSpectrum PhaseCoordinate

variable {n : ℕ}

private local instance (n : ℕ) (K : Type) [RCLike K] : MeasurableSpace (GeneralLinear n K) := borel _
private local instance (n : ℕ) (K : Type) [RCLike K] : BorelSpace (GeneralLinear n K) := ⟨rfl⟩

set_option maxHeartbeats 800000 in
/-- The upper-cell comparison with the explicit product and self-dual entry measure. -/
theorem glReal_entryValue (a : ℝˣ) (p : Equiv.Perm (Fin n))
    {π : HilbertRepresentation.{0,b} (glRealComplete n).pair.leviSubgroup}
    (hi : π.IsIrreducible) (hu : π.IsUnitary)
    (he : (glRealComplete n).Returns rfl rfl π (glRealTitsLift (complete_based p)))
    {δ : Fin n → RealCharacterData} (hδ : ∀ k, (δ k).exponent = 0)
    (hχ : (glRealComplete n).HasEntryCharacters (onZero π) (fun k => (δ k).character)) :
    let P := glRealComplete n
    let T := glRealDirections n
    let t := P.phaseParameter hi hu
    ∃! A, P.UpperComparison rfl (realScaledCharacter a) a T p π t A ∧
      T.EntryValue p (glRealFrame completeLabel) (groundScale a)
        (fun z => realEntryProduct a δ hδ p (P.entryCoordinates rfl rfl z)) π t A := by
  obtain ⟨A,q,hA⟩ := glReal_upperComparison a p hi hu he
  have hi' := ((glRealComplete n).phaseParameter_spec hi hu).1.irreducible hi
  have hu' : (onZero π).IsUnitary := fun m => hu ⟨m,m.property.1⟩
  refine ⟨A,⟨q,?_⟩,fun B hB => hA B hB.1⟩
  apply (glRealDirections n).entryValue_of_inversions p _ q.normalized hi' hu'
    (groundScale_pos a).ne' (glReal_moves (complete_based p))
  exact fun _ d => funext (glReal_inversionMultiplier hδ d hi'.1 hχ p _)

set_option maxHeartbeats 800000 in
/-- The upper-cell comparison with the explicit product and self-dual entry measure. -/
theorem glComplex_entryValue (a : ℝˣ) (p : Equiv.Perm (Fin n))
    {π : HilbertRepresentation.{0,b} (glComplexComplete n).pair.leviSubgroup}
    (hi : π.IsIrreducible) (hu : π.IsUnitary)
    (he : (glComplexComplete n).Returns rfl rfl π (glComplexTitsLift (complete_based p)))
    {δ : Fin n → ComplexCharacterData} (hδ : ∀ k, (δ k).exponent = 0)
    (hχ : (glComplexComplete n).HasEntryCharacters (onZero π) (fun k => (δ k).character)) :
    let P := glComplexComplete n
    let T := glComplexDirections n
    let t := P.phaseParameter hi hu
    ∃! A, P.UpperComparison rfl (complexScaledCharacter (realToComplex a)) a T p π t A ∧
      T.EntryValue p (glComplexFrame completeLabel) (complexLebesgueScale (realToComplex a))
        (fun z => complexEntryProduct a δ hδ p (P.entryCoordinates rfl rfl z)) π t A := by
  obtain ⟨A,q,hA⟩ := glComplex_upperComparison a p hi hu he
  have hi' := ((glComplexComplete n).phaseParameter_spec hi hu).1.irreducible hi
  have hu' : (onZero π).IsUnitary := fun m => hu ⟨m,m.property.1⟩
  refine ⟨A,⟨q,?_⟩,fun B hB => hA B hB.1⟩
  apply (glComplexDirections n).entryValue_of_inversions p _ q.normalized hi' hu'
    (complexLebesgueScale_pos (realToComplex a)).ne' (glComplex_moves (complete_based p))
  exact fun _ d => funext (glComplex_inversionMultiplier hδ d hi'.1 hχ p _)

end ClassicalForm
end Langlands.Endoscopy.GenericIntertwining
