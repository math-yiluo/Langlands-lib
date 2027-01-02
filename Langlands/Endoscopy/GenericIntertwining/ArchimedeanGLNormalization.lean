import Langlands.Endoscopy.GenericIntertwining.ArchimedeanEntryCharacter
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanEntryValue

/-! # Pinned normalization and the upper Whittaker equation for complete linear flags -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.ClassicalForm

open Langlands.RealReductive Langlands.Shimura _root_.MeasureTheory Langlands.HarmonicAnalysis
  Langlands.LocalFactor Langlands.LocalFactor.Archimedean ArchimedeanFactors
  SmoothModel SmoothModel.Component SmoothModel.PhaseCoordinate SmoothModel.RootSpectrum MatrixFrame

universe b

variable {n : ℕ}

private local instance (n : ℕ) (K : Type) [RCLike K] : MeasurableSpace (GeneralLinear n K) := borel _
private local instance (n : ℕ) (K : Type) [RCLike K] : BorelSpace (GeneralLinear n K) := ⟨rfl⟩

section

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type*} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {S V : ParabolicPair R}

private local instance (w : WeylLift S V) : MeasurableSpace w.domain := borel _
private local instance (w : WeylLift S V) : BorelSpace w.domain := ⟨rfl⟩

/-- The integral uses the self-dual entry measure and pinned quotient product,
allowing compensating changes of scale and equality on a nonempty open set. -/
def glRealNormalization (a : ℝˣ) (p : Equiv.Perm (Fin n))
    (π : HilbertRepresentation.{0,b} (glRealComplete n).pair.leviSubgroup)
    (I : ((glRealDirections n).lift p).IntegralData) : Prop :=
  ∃ (δ : Fin n → RealCharacterData) (hδ : ∀ k, (δ k).exponent = 0),
    (glRealComplete n).HasEntryCharacters (onZero π) (fun k => (δ k).character) ∧
    I.Matches ((glRealFrame completeLabel).volume (groundScale a) ((glRealDirections n).lift p))
      (fun z => realEntryProduct a δ hδ p ((glRealComplete n).entryCoordinates rfl rfl z))

/-- The integral uses the self-dual entry measure and pinned quotient product,
allowing compensating changes of scale and equality on a nonempty open set. -/
def glComplexNormalization (a : ℝˣ) (p : Equiv.Perm (Fin n))
    (π : HilbertRepresentation.{0,b} (glComplexComplete n).pair.leviSubgroup)
    (I : ((glComplexDirections n).lift p).IntegralData) : Prop :=
  ∃ (δ : Fin n → ComplexCharacterData) (hδ : ∀ k, (δ k).exponent = 0),
    (glComplexComplete n).HasEntryCharacters (onZero π) (fun k => (δ k).character) ∧
    I.Matches ((glComplexFrame completeLabel).volume (complexLebesgueScale (realToComplex a)) ((glComplexDirections n).lift p))
      (fun z => complexEntryProduct a δ hδ p ((glComplexComplete n).entryCoordinates rfl rfl z))

end

section Real

variable (a : ℝˣ) (p : Equiv.Perm (Fin n))
  {π : HilbertRepresentation.{0,b} (glRealComplete n).pair.leviSubgroup}
  (hi : π.IsIrreducible) (hu : π.IsUnitary)
  (he : (glRealComplete n).Returns rfl rfl π (glRealTitsLift (complete_based p)))

include he in
set_option maxHeartbeats 800000 in
/-- One operator works for every matching integral and every compact character presentation. -/
theorem glReal_normalized :
    let P := glRealComplete n
    let T := glRealDirections n
    let t := P.phaseParameter hi hu
    (∃ I, glRealNormalization a p π I) ∧
    ∃! A, P.UpperComparison rfl (realScaledCharacter a) a T p π t A ∧
      ∀ I, glRealNormalization a p π I → ∀ B, I.HasValue (onZero π) t B ↔ B = A := by
  obtain ⟨δ,hδ,hχ⟩ := glReal_entryCharacters hi hu
  obtain ⟨A,⟨q,v⟩,_⟩ := glReal_entryValue a p hi hu he hδ hχ
  obtain ⟨I,hμ,hf⟩ := v.data
  have hI : glRealNormalization a p π I :=
    ⟨δ,hδ,hχ,by rw [← hμ,← hf]; exact I.matches_self⟩
  have h := glReal_upperComparison a p hi hu he
  refine ⟨⟨I,hI⟩,A,⟨q,?_⟩,fun _ hB => h.unique hB.1 q⟩
  rintro J ⟨ε,hε,hη,hJ⟩ B
  obtain ⟨A',⟨q',v'⟩,_⟩ := glReal_entryValue a p hi hu he hε hη
  exact (v'.value J hJ B).trans (by rw [h.unique q' q])

include he in
set_option maxHeartbeats 800000 in
/-- The Whittaker equation for any regular value of the normalized integral. -/
theorem glReal_whittaker {I : ((glRealDirections n).lift p).IntegralData}
    (hI : glRealNormalization a p π I)
    {A : ((glRealDirections n).lift p).Operator (onZero π) ((glRealComplete n).phaseParameter hi hu)}
    (hA : I.HasValue (onZero π) ((glRealComplete n).phaseParameter hi hu) A)
    {μ : Measure (glRealComplete n).pair.nilradicalSubgroup} {hμ : μ.IsHaarMeasure}
    {ℓ : π.Space →L[ℂ] ℂ} (hn : ℓ ≠ 0) :
    let P := glRealComplete n
    let w := (glRealDirections n).lift p
    let t := P.phaseParameter hi hu
    let χ := P.upperCharacter rfl (realScaledCharacter a)
    let C := P.upperCell rfl μ hμ
    ∀ (Ω : ∀ z, Whittaker.functionals _ χ (Ind P.pair (onZero π) z))
      (Ωw : ∀ z, Whittaker.functionals _ χ (Ind P.pair (w.act (onZero π)) z)),
      EntireJacquet C χ (onZero π) ℓ.toLinearMap Ω →
      EntireJacquet C χ (w.act (onZero π)) ℓ.toLinearMap Ωw →
      (Ωw (w.parameter t)).val.comp A.toLinearMap = (Ω t).val := by
  obtain ⟨_,B,⟨q,h⟩,_⟩ := glReal_normalized a p hi hu he
  have e := (h I hI A).mp hA
  subst A
  exact fun _ _ hΩ hΩw => q.equation hn hΩ hΩw

end Real

section Complex

variable (a : ℝˣ) (p : Equiv.Perm (Fin n))
  {π : HilbertRepresentation.{0,b} (glComplexComplete n).pair.leviSubgroup}
  (hi : π.IsIrreducible) (hu : π.IsUnitary)
  (he : (glComplexComplete n).Returns rfl rfl π (glComplexTitsLift (complete_based p)))

include he in
set_option maxHeartbeats 800000 in
/-- One operator works for every matching integral and every compact character presentation. -/
theorem glComplex_normalized :
    let P := glComplexComplete n
    let T := glComplexDirections n
    let t := P.phaseParameter hi hu
    (∃ I, glComplexNormalization a p π I) ∧
    ∃! A, P.UpperComparison rfl (complexScaledCharacter (realToComplex a)) a T p π t A ∧
      ∀ I, glComplexNormalization a p π I → ∀ B, I.HasValue (onZero π) t B ↔ B = A := by
  obtain ⟨δ,hδ,hχ⟩ := glComplex_entryCharacters hi hu
  obtain ⟨A,⟨q,v⟩,_⟩ := glComplex_entryValue a p hi hu he hδ hχ
  obtain ⟨I,hμ,hf⟩ := v.data
  have hI : glComplexNormalization a p π I :=
    ⟨δ,hδ,hχ,by rw [← hμ,← hf]; exact I.matches_self⟩
  have h := glComplex_upperComparison a p hi hu he
  refine ⟨⟨I,hI⟩,A,⟨q,?_⟩,fun _ hB => h.unique hB.1 q⟩
  rintro J ⟨ε,hε,hη,hJ⟩ B
  obtain ⟨A',⟨q',v'⟩,_⟩ := glComplex_entryValue a p hi hu he hε hη
  exact (v'.value J hJ B).trans (by rw [h.unique q' q])

include he in
set_option maxHeartbeats 800000 in
/-- The Whittaker equation for any regular value of the normalized integral. -/
theorem glComplex_whittaker {I : ((glComplexDirections n).lift p).IntegralData}
    (hI : glComplexNormalization a p π I)
    {A : ((glComplexDirections n).lift p).Operator (onZero π) ((glComplexComplete n).phaseParameter hi hu)}
    (hA : I.HasValue (onZero π) ((glComplexComplete n).phaseParameter hi hu) A)
    {μ : Measure (glComplexComplete n).pair.nilradicalSubgroup} {hμ : μ.IsHaarMeasure}
    {ℓ : π.Space →L[ℂ] ℂ} (hn : ℓ ≠ 0) :
    let P := glComplexComplete n
    let w := (glComplexDirections n).lift p
    let t := P.phaseParameter hi hu
    let χ := P.upperCharacter rfl (complexScaledCharacter (realToComplex a))
    let C := P.upperCell rfl μ hμ
    ∀ (Ω : ∀ z, Whittaker.functionals _ χ (Ind P.pair (onZero π) z))
      (Ωw : ∀ z, Whittaker.functionals _ χ (Ind P.pair (w.act (onZero π)) z)),
      EntireJacquet C χ (onZero π) ℓ.toLinearMap Ω →
      EntireJacquet C χ (w.act (onZero π)) ℓ.toLinearMap Ωw →
      (Ωw (w.parameter t)).val.comp A.toLinearMap = (Ω t).val := by
  obtain ⟨_,B,⟨q,h⟩,_⟩ := glComplex_normalized a p hi hu he
  have e := (h I hI A).mp hA
  subst A
  exact fun _ _ hΩ hΩw => q.equation hn hΩ hΩw

end Complex

end Langlands.Endoscopy.GenericIntertwining.ClassicalForm
