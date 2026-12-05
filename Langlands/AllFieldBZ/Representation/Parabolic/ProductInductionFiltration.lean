import Langlands.AllFieldBZ.Representation.Induction.BlockFactors
import Langlands.AllFieldBZ.Representation.Induction.Equivalences
import Langlands.AllFieldBZ.Representation.Parabolic.InductionFactorMatchingProof
import Langlands.Representation.Tensor.ExternalFiltration

/-! A slot filtration in ordered normalized induction over a local field. -/

noncomputable section

set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.AllFieldBZ.Parabolic

open Langlands.GeneralLinear

universe uF uV uW

variable {F : LocalFieldPackage.{uF}} (T : F.TopologicalData) {n : ℕ} (B : BlockShape n)

private def inductionFiltration {V : Type uV} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (B.Levi F.Carrier) V)
    {m : ℕ} (s : ObjectRepFiltration (Rep.of ρ) m) :
    letI := T.topology
    letI := T.generalLinearTopologicalGroup n
    ObjectRepFiltration (Rep.of (T.normalizedParabolicInduced B ρ)) m := by
  let _ := T.topology
  let _ := T.generalLinearTopologicalGroup n
  exact Induction.valueFiltration (B.parabolic F.Carrier)
    (twist (T.parabolicHalfModulus B) (ρ.comp (B.leviProjection F.Carrier)))
    (fun i => (s.subrepresentation i).toSubmodule)
    (fun _ _ h => s.monotone_subrepresentation h)
    (congrArg Subrepresentation.toSubmodule s.subrepresentation_zero)
    (congrArg Subrepresentation.toSubmodule s.subrepresentation_last)

private def inductionFiltrationGradedEquiv {V : Type uV} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (B.Levi F.Carrier) V)
    {m : ℕ} (s : ObjectRepFiltration (Rep.of ρ) m) (i : Fin m) :
    letI := T.topology
    letI := T.generalLinearTopologicalGroup n
    IsSmooth ρ → ((inductionFiltration T B ρ s).gradedRepresentation i).ρ.Equiv
      (T.normalizedParabolicInduced B (s.gradedRepresentation i).ρ) := by
  let _ := T.topology
  let _ := T.generalLinearTopologicalGroup n
  intro hρ
  have hgraded : IsSmooth (s.gradedRepresentation i).ρ :=
    isSmooth_of_surjective (s.gradedProjection i).hom (s.gradedProjection_surjective i)
      (isSmooth_of_injective (FactorMatchingProof.subrepInclusion _)
        Subtype.val_injective hρ)
  exact (nonempty_valueQuotient_equiv_induced T B ρ s i _
    (normalizedInducedSurjectivity_of_smoothInductionSurjectivity T B
      Induction.smoothInductionSurjectivity) hρ hgraded (Representation.Equiv.refl _)).some

variable {V : Fin B.length → Type uV}
  [∀ k, AddCommGroup (V k)] [∀ k, Module ℂ (V k)]
  (ρ : ∀ k, Representation ℂ (GeneralLinear (B.size k) F.Carrier) (V k))
  (j : Fin B.length) {m : ℕ} (s : ObjectRepFiltration (Rep.of (ρ j)) m)

/-- Lift the indicated block filtration to the tensor, then filter induced
functions by their value subspaces. -/
def productSlotFiltration :
    letI := T.topology
    letI := T.generalLinearTopologicalGroup n
    ObjectRepFiltration (Rep.of (T.normalizedProductInduced B ρ)) m :=
  inductionFiltration T B (B.blockTensor ρ) (FiniteTensor.externalSlotFiltration ρ j s)

variable {W : Fin B.length → Type uW}
  [∀ k, AddCommGroup (W k)] [∀ k, Module ℂ (W k)]
  (τ : ∀ k, Representation ℂ (GeneralLinear (B.size k) F.Carrier) (W k))

/-- An injection from one slot quotient induces an injection from the
corresponding grade of the full product into the supplied replacement product. -/
theorem exists_injective_productSlotFiltration_graded (i : Fin m)
    (e : ∀ k : ({j}ᶜ : Set (Fin B.length)), (ρ k).Equiv (τ k))
    (f : (s.gradedRepresentation i).ρ.IntertwiningMap (τ j)) (hf : Function.Injective f) :
    letI := T.topology
    letI := T.generalLinearTopologicalGroup n
    (∀ k, IsSmooth (ρ k)) →
    ∃ g : ((productSlotFiltration T B ρ j s).gradedRepresentation i).ρ.IntertwiningMap
      (T.normalizedProductInduced B τ), Function.Injective g := by
  let _ := T.topology
  let _ := T.generalLinearTopologicalGroup n
  intro hρ
  let a := inductionFiltrationGradedEquiv T B (B.blockTensor ρ)
    (FiniteTensor.externalSlotFiltration ρ j s) i (FiniteTensor.isSmooth_external ρ hρ)
  let b := FiniteTensor.externalSlotFiltrationGradedMap ρ j s τ i e f
  have hb := FiniteTensor.externalSlotFiltrationGradedMap_injective ρ j s τ i e f hf
  exact ⟨(T.normalizedParabolicInducedMap B b).comp a.toIntertwiningMap,
    (T.normalizedParabolicInducedMap_injective B b hb).comp a.injective⟩

end Langlands.AllFieldBZ.Parabolic
