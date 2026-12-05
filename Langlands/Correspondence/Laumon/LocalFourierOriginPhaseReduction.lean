import Langlands.Correspondence.Laumon.OriginPhaseIso
import Langlands.Correspondence.Laumon.OriginPhaseEquivariance

/-!
# Proof of the reduction of the finite-origin phase

`localFourierOriginPhaseReduction` proves `LocalFourierOriginPhaseReductionStatement`. The
specialization triangle, the lisse vanishing at infinity, the perversity computation of the
generic cone and the chart comparison for arbitrary source morphisms together imply
`LocalFourierOriginPhaseFromVanishingCyclesStatement`.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry Pretriangulated MonoidalCategory
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

set_option maxHeartbeats 200000 in
/-- **The finite-origin phase from its inputs.** The argument is that of Fu 2014, Lemma 4.1. The
lisse vanishing at infinity is Laumon 1987, (1.3.1.2) and (2.3.3.1)(i); the chart comparison
hypothesis extends Laumon 1987, Lemme (2.4.2.1)(i), from source isomorphisms to arbitrary source
morphisms. -/
theorem localFourierOriginPhaseReduction : LocalFourierOriginPhaseReductionStatement.{u} := by
  intro hT hL hB hD k _ _ ℓ _ _ ψ hψ
  obtain ⟨U, hU, -, hTri, -⟩ := hT k ℓ
  obtain ⟨S, T, bc, hS, hK⟩ := hD k ℓ ψ .zeroInfinity
  refine ⟨S, T, U, bc, hS, hU, fun K hKp => ?_⟩
  have hb : boundedConstructible (condensedRingObj (Profinite.padicAlgClRingObj ℓ) _)
      (localFourierOriginRestriction ℓ K) :=
    boundedConstructible_leftDerivedUpperStar_obj_of_scheme _ (endTraitToChart k .zero) K.obj
      K.property
  obtain ⟨h, h₀, htri⟩ := hTri _ hb
  obtain ⟨V, ⟨c⟩⟩ := hB k ℓ K hKp h
  obtain ⟨t, ht, hY⟩ := hK K
  obtain ⟨θ, hθ, heq⟩ := hY (D((puncturedEndToTrait k .zero)_!open⟦Profinite.padicAlgClRingObj ℓ⟧).obj
    (localFourierInput ℓ V))
  exact isLocalFourierOriginPhase_of_parts ℓ ψ S T U bc K h h₀ V c t θ htri ht hθ
    (localFourierOriginPhaseIso_of_inputs ℓ hL ψ hψ T U bc (fun K' => (hK K').imp fun _ h => h.1)
      K h h₀ V c t θ htri ht hθ)
    (localFourierOriginPhaseEquivariant_of_inputs ℓ ψ S T bc K h h₀ V c t θ heq)

end Langlands.Henniart.Laumon
