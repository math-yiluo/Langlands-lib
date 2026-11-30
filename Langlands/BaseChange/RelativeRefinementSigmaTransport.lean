import Langlands.BaseChange.RelativeRefinementCoordinates
import Langlands.Representation.EquivalencePullback

noncomputable section
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

namespace Langlands.BaseChange.TwistedLeviPaleyWiener

open GeneralLinear Geometric Parabolic Induction

universe u v z

variable {p : ℕ} [Fact p.Prime] {D : PadicField.{v} p} (T : D.TopologicalData)
  {n : ℕ} (B : BlockShape n) (S : BlockRefinement B)
  {V : Type z} [AddCommGroup V] [Module ℂ V]

local notation "E" => PadicField.Carrier D
local notation "C" => B.flatten S
local notation "χ" => relativeLeviHalfModulus T B S

section Jacquet

variable (h : (B.flatten S).parabolic D.Carrier ≤ B.parabolic D.Carrier)
  (ρ : Representation ℂ (B.Levi D.Carrier) V)

/-- The positive half modulus recovers the unnormalized relative Jacquet
action after transport of the normalized refined action to the fine Levi. -/
def relativeJacquetHalfModulusEquiv :
    (relJacquet h ρ).Equiv
      (twist χ ((T.normalizedRefinedJacquet B S ρ).comp (flattenedLeviEquiv E B S).toMonoidHom)) where
  toLinearEquiv := relativeJacquetQuotientEquiv S ρ
  isIntertwining' m := by
    apply LinearMap.ext
    intro q
    have mkSurjective : Function.Surjective (relJacquetMk C ρ) := Jacquet.mk_surjective _ _
    obtain ⟨vector, rfl⟩ := mkSurjective q
    change relativeJacquetQuotientEquiv S ρ (relJacquet h ρ m (relJacquetMk C ρ vector)) =
      (χ m : ℂ) • T.normalizedRefinedJacquet B S ρ (flattenedLeviEquiv E B S m)
        (relativeJacquetQuotientEquiv S ρ (relJacquetMk C ρ vector))
    rw [relJacquet_mk, relativeJacquetQuotientEquiv_mk, relativeJacquetQuotientEquiv_mk,
      relLeviSection_val_flatten E B S h]
    exact FirstAdjointness.refinedJacquetMk_levi T B S ρ (flattenedLeviEquiv E B S m) vector

@[simp]
theorem relativeJacquetHalfModulusEquiv_mk (vector : V) :
    relativeJacquetHalfModulusEquiv T B S h ρ (relJacquetMk C ρ vector) =
      refinedJacquetMk B S ρ vector :=
  relativeJacquetQuotientEquiv_mk S ρ vector

/-- Any operator on the refined Jacquet quotient with the same action on
representatives is transported from the descended relative operator. -/
theorem relativeJacquetHalfModulusEquiv_sigma
    {F : Type u} [CommRing F] [Algebra F D.Carrier] (σ : D.Carrier ≃ₐ[F] D.Carrier)
    (A : ρ.Equiv (ρ.comp (leviAut σ B).toMonoidHom))
    (A' : Module.End ℂ (RefinedJacquetModule B S ρ))
    (hA' : ∀ vector, A' (refinedJacquetMk B S ρ vector) = refinedJacquetMk B S ρ (A vector))
    (q : RelJacquetModule C ρ) :
    relativeJacquetHalfModulusEquiv T B S h ρ (relJacquetSigmaIntertwiner σ h A q) =
      A' (relativeJacquetHalfModulusEquiv T B S h ρ q) := by
  have mkSurjective : Function.Surjective (relJacquetMk C ρ) := Jacquet.mk_surjective _ _
  obtain ⟨vector, rfl⟩ := mkSurjective q
  rw [relJacquetSigmaIntertwiner_mk, relativeJacquetHalfModulusEquiv_mk,
    relativeJacquetHalfModulusEquiv_mk, hA']

end Jacquet

section Induction

variable {F : Type u} [CommRing F] [TopologicalSpace F] [Algebra F D.Carrier]

local notation "refinedCoefficient" ρ =>
  MonoidHom.comp (twist χ⁻¹ ρ) (MulEquiv.toMonoidHom (MulEquiv.symm (flattenedLeviEquiv E B S)))

local notation "normalizedInduced" ρ => T.normalizedRefinedInduced B S (refinedCoefficient ρ)

/-- Cancelling the two scalar twists does not change the induced section values. -/
theorem relativeInductionEquiv_eval (ρ : Representation ℂ ((C).Levi E) V) :
    letI := T.topology
    letI := T.leviTopologicalGroup B
    ∀ (f : SmoothFunctions (relParabolic E B C) (ρ.comp (relProjection E B C))) (g : B.Levi E),
      eval (refinedParabolic E B S)
          (refinedInducingRepresentation B S (T.refinedLeviHalfModulus B S) (refinedCoefficient ρ))
          (relativeInductionEquiv T B S ρ f) g =
        eval (relParabolic E B C) (ρ.comp (relProjection E B C)) f g := by
  let := T.topology
  let := T.leviTopologicalGroup B
  intro f g
  simp only [relativeInductionEquiv, relativeInductionHalfTwistEquiv, Representation.Equiv.trans_apply]
  erw [smoothInducedSubgroupCongr_eval, Induction.smoothInducedEquiv_eval,
    Induction.smoothInducedEquiv_eval]

/-- Transport the actual relative induction intertwiner to the normalized
refined induction with the inverse half-modulus coefficient. -/
def normalizedRelativeInducedSigmaIntertwiner :
    letI := T.topology
    letI := T.valuativeRel
    letI := T.localField
    letI := T.leviTopologicalGroup B
    ∀ [IsModuleTopology F D.Carrier] (σ : D.Carrier ≃ₐ[F] D.Carrier)
      (ρ : Representation ℂ ((B.flatten S).Levi D.Carrier) V),
      ρ.Equiv (ρ.comp (leviAut σ C).toMonoidHom) →
        (normalizedInduced ρ).Equiv ((normalizedInduced ρ).comp (leviAut σ B).toMonoidHom) := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  let := T.leviTopologicalGroup B
  intro _ σ ρ A
  let e := relativeInductionEquiv T B S ρ
  exact e.symm.trans ((relInducedSigmaIntertwiner σ B C ρ A).trans
    (Cohomology.HyperextAbutment.equivComp e (leviAut σ B).toMonoidHom))

/-- The normalized transport is inverse pullback followed by the original
operator on the coefficient space. -/
def NormalizedRelativeInducedSigmaEval : Prop := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  let := T.leviTopologicalGroup B
  exact ∀ [IsModuleTopology F D.Carrier] (σ : D.Carrier ≃ₐ[F] D.Carrier)
    (ρ : Representation ℂ ((B.flatten S).Levi D.Carrier) V)
    (A : ρ.Equiv (ρ.comp (leviAut σ C).toMonoidHom)) (f : SmoothFunctions
      (refinedParabolic E B S)
      (refinedInducingRepresentation B S (T.refinedLeviHalfModulus B S) (refinedCoefficient ρ)))
    (g : B.Levi E),
    eval _ _ (normalizedRelativeInducedSigmaIntertwiner T B S σ ρ A f) (leviAut σ B g) =
      A (eval _ _ f g)

theorem normalizedRelativeInducedSigmaEval :
    NormalizedRelativeInducedSigmaEval T B S (F := F) (V := V) := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  let := T.leviTopologicalGroup B
  intro _ σ ρ A f g
  let e := relativeInductionEquiv T B S ρ
  obtain ⟨sectionValue, rfl⟩ := e.surjective f
  change eval _ _ (e (relInducedSigmaIntertwiner σ B C ρ A (e.symm (e sectionValue))))
      (leviAut σ B g) = A (eval _ _ (e sectionValue) g)
  rw [e.symm_apply_apply]
  erw [relativeInductionEquiv_eval T B S ρ (relInducedSigmaIntertwiner σ B C ρ A sectionValue),
    relativeInductionEquiv_eval T B S ρ sectionValue, eval_relInducedSigmaIntertwiner]
  rw [MulEquiv.symm_apply_apply]

end Induction

end Langlands.BaseChange.TwistedLeviPaleyWiener
