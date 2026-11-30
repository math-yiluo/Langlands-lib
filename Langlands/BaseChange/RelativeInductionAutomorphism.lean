import Langlands.BaseChange.RelativeRefinementSigmaTransport
import Langlands.BaseChange.RelativeRefinementCoordinates
import Langlands.BaseChange.ParabolicOrbitNormalizedAutomorphism
import Langlands.Representation.Classification.NestedInductionProof
import Langlands.Representation.Parabolic.RefinedJacquetTensor

/-! # Entrywise transport in relative induction and Jacquet normalization -/

noncomputable section

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace Langlands.BaseChange.TwistedLeviPaleyWiener

open GeneralLinear Geometric Induction

universe u v z z'

section FlattenedLevi

variable {F : Type u} [Field F] {E : Type v} [Field E] [Algebra F E]
  (σ : E ≃ₐ[F] E) {n : ℕ} (B : BlockShape n) (S : BlockRefinement B)

/-- The entrywise action in the flattened Levi coordinates agrees with the
entrywise action in the containing Levi. -/
theorem flattenedLeviEquiv_entrywise_val (m : (B.flatten S).Levi E) :
    (flattenedLeviEquiv E B S (leviAut σ (B.flatten S) m)).val =
      leviAut σ B (flattenedLeviEquiv E B S m).val := by
  apply B.leviEmbedding_injective E
  rw [flattenedLeviEquiv_embedding, ← entrywiseAut_leviEmbedding,
    ← entrywiseAut_leviEmbedding, flattenedLeviEquiv_embedding]

end FlattenedLevi

variable {p : ℕ} [Fact p.Prime] {D : PadicField.{v} p} (T : D.TopologicalData)
  {n : ℕ} (B : BlockShape n) (S : BlockRefinement B)

local notation "E" => D.Carrier
local notation "C" => B.flatten S
local notation "χ" => relativeLeviHalfModulus T B S
local notation "P" => relParabolic E B C
local notation "infl" => relProjection E B C

section Modulus

variable {F : Type u} [Field F] [TopologicalSpace F] [Algebra F D.Carrier]

/-- The relative half modulus in the flattened coordinates is σ-invariant. -/
theorem relativeLeviHalfModulus_entrywise :
    letI := T.topology
    ∀ [IsModuleTopology F E] (σ : E ≃ₐ[F] E) (m : (C).Levi E),
      χ (leviAut σ C m) = χ m := by
  let := T.topology
  intro _ σ m
  let e := flattenedLeviEquiv E B S
  have h₁ := NestedInductionProof.leviModulus_flatten T B S (e (leviAut σ C m))
  have h₂ := NestedInductionProof.leviModulus_flatten T B S (e m)
  rw [e.symm_apply_apply, T.leviModulus_entrywise C σ, flattenedLeviEquiv_entrywise_val,
    T.leviModulus_entrywise B σ] at h₁
  rw [e.symm_apply_apply] at h₂
  have hδ : T.refinedLeviModulus B S (e (leviAut σ C m)) =
      T.refinedLeviModulus B S (e m) := mul_left_cancel (h₁.trans h₂.symm)
  apply Units.ext
  change (T.refinedLeviHalfModulus B S (e (leviAut σ C m)) : ℂ) =
    (T.refinedLeviHalfModulus B S (e m) : ℂ)
  rw [T.refinedLeviHalfModulus_apply, T.refinedLeviHalfModulus_apply, hδ]

end Modulus

section Induction

variable {V : Type z} [AddCommGroup V] [Module ℂ V]

set_option quotPrecheck false in
local notation "normalizedCoefficient" => fun ρ =>
  ((twist χ⁻¹ ρ).comp (flattenedLeviEquiv E B S).symm.toMonoidHom)
local notation "normalized" => fun ρ => T.normalizedRefinedInduced B S (normalizedCoefficient ρ)
local notation "Q" => refinedParabolic E B S
local notation "inducing" => fun ρ =>
  refinedInducingRepresentation B S (T.refinedLeviHalfModulus B S) (normalizedCoefficient ρ)

variable {F : Type u} [Field F] [TopologicalSpace F] [Algebra F D.Carrier]

/-- The relative σ-intertwiner on functions, transported to normalized induction. -/
def relativeNormalizedInductionSigmaEquiv :
    letI := T.topology
    letI := T.valuativeRel
    letI := T.localField
    letI := T.leviTopologicalGroup B
    ∀ [IsModuleTopology F E] (σ : E ≃ₐ[F] E)
      (ρ : Representation ℂ ((C).Levi E) V)
      (_a : ρ.Equiv (ρ.comp (leviAut σ C).toMonoidHom)),
      (normalized ρ).Equiv ((normalized ρ).comp (leviAut σ B).toMonoidHom) := by
  letI := T.topology
  letI := T.valuativeRel
  letI := T.localField
  letI := T.leviTopologicalGroup B
  intro _ σ ρ a
  let e := relativeInductionEquiv T B S ρ
  exact (e.symm.trans (relInducedSigmaIntertwiner σ B C ρ a)).trans
    (Representation.Equiv.mk e.toLinearEquiv (fun m => e.isIntertwining' (leviAut σ B m)))

/-- The same coefficient intertwiner acts on normalized section values. -/
theorem relativeNormalizedInductionSigmaEquiv_eval :
    letI := T.topology
    letI := T.valuativeRel
    letI := T.localField
    letI := T.leviTopologicalGroup B
    ∀ [IsModuleTopology F E] (σ : E ≃ₐ[F] E)
      (ρ : Representation ℂ ((C).Levi E) V)
      (a : ρ.Equiv (ρ.comp (leviAut σ C).toMonoidHom))
      (f : SmoothFunctions P (ρ.comp infl)) (g : B.Levi E),
      eval Q (inducing ρ) (relativeNormalizedInductionSigmaEquiv T B S σ ρ a
        (relativeInductionEquiv T B S ρ f)) (leviAut σ B g) =
        a (eval Q (inducing ρ) (relativeInductionEquiv T B S ρ f) g) := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  let := T.leviTopologicalGroup B
  intro _ σ ρ a f g
  let e := relativeInductionEquiv T B S ρ
  change eval Q (inducing ρ)
    (e (relInducedSigmaIntertwiner σ B C ρ a (e.symm (e f)))) (leviAut σ B g) =
      a (eval Q (inducing ρ) (e f) g)
  rw [e.symm_apply_apply, relativeInductionEquiv_eval, eval_relInducedSigmaIntertwiner,
    (leviAut σ B).symm_apply_apply, relativeInductionEquiv_eval]

end Induction

section Jacquet

variable {V : Type z} [AddCommGroup V] [Module ℂ V]
  {W : Type z'} [AddCommGroup W] [Module ℂ W]
  (h : (B.flatten S).parabolic D.Carrier ≤ B.parabolic D.Carrier)
  (ρ : Representation ℂ (B.Levi D.Carrier) V)
  {τ : Representation ℂ (B.Levi D.Carrier) W}

/-- Twisting the relative Jacquet representation by the inverse half modulus
identifies it with the normalized quotient read on the flattened Levi. -/
def relativeJacquetNormalizedEquiv :
    Representation.Equiv (twist (V := RelJacquetModule C ρ) χ⁻¹
        (relJacquet (B := B) h ρ))
      ((T.normalizedRefinedJacquet B S ρ).comp (flattenedLeviEquiv E B S).toMonoidHom) :=
  Representation.Equiv.mk (relativeJacquetQuotientEquiv S ρ) (by
    intro m
    apply LinearMap.ext
    intro q
    obtain ⟨x, rfl⟩ := Jacquet.mk_surjective (ρ.comp (P).subtype) (infl).ker q
    change relativeJacquetQuotientEquiv S ρ
        ((χ⁻¹ m : ℂ) • relJacquet h ρ m (relJacquetMk C ρ x)) =
      T.normalizedRefinedJacquet B S ρ (flattenedLeviEquiv E B S m)
        (relativeJacquetQuotientEquiv S ρ (relJacquetMk C ρ x))
    rw [map_smul, relJacquet_mk, relativeJacquetQuotientEquiv_mk,
      relativeJacquetQuotientEquiv_mk, T.normalizedRefinedJacquet_mk, relLeviSection_val_flatten]
    rfl)

/-- Under an ambient equivalence, the normalized comparison applies the
ambient equivalence to the representatives of the coinvariant classes. -/
def relativeJacquetNormalizedCongr (e : ρ.Equiv τ) :
    Representation.Equiv (twist (V := RelJacquetModule C ρ) χ⁻¹
        (relJacquet (B := B) h ρ))
      ((T.normalizedRefinedJacquet B S τ).comp (flattenedLeviEquiv E B S).toMonoidHom) :=
  (relativeJacquetNormalizedEquiv T B S h ρ).trans
    (CuspidalSupport.equivComp (RefinedJacquetTensor.normalizedRefinedJacquetCongr T B S e)
      (flattenedLeviEquiv E B S).toMonoidHom)

@[simp] theorem relativeJacquetNormalizedCongr_mk (e : ρ.Equiv τ) (x : V) :
    relativeJacquetNormalizedCongr T B S h ρ e (relJacquetMk C ρ x) =
      refinedJacquetMk B S τ (e x) := by
  change RefinedJacquetTensor.normalizedRefinedJacquetCongr T B S e
    (relativeJacquetQuotientEquiv S ρ (relJacquetMk C ρ x)) = _
  rw [relativeJacquetQuotientEquiv_mk, RefinedJacquetTensor.normalizedRefinedJacquetCongr_mk]

variable {F : Type u} [Field F] [Algebra F D.Carrier]
  (σ : D.Carrier ≃ₐ[F] D.Carrier)
  (a : ρ.Equiv (ρ.comp (leviAut σ B).toMonoidHom))
  (b : τ.Equiv (τ.comp (leviAut σ B).toMonoidHom))

/-- The quotient comparison commutes with the relative and normalized
entrywise operators when the ambient equivalence does. -/
theorem relativeJacquetNormalizedCongr_entrywise (e : ρ.Equiv τ)
    (hab : ∀ x, e (a x) = b (e x)) (q : RelJacquetModule C ρ) :
    relativeJacquetNormalizedCongr T B S h ρ e (relJacquetSigmaIntertwiner σ h a q) =
      refinedJacquetEntrywiseMap σ B S b.toIntertwiningMap
        (relativeJacquetNormalizedCongr T B S h ρ e q) := by
  obtain ⟨x, rfl⟩ := Jacquet.mk_surjective (ρ.comp (P).subtype) (infl).ker q
  rw [relJacquetSigmaIntertwiner_mk, relativeJacquetNormalizedCongr_mk,
    relativeJacquetNormalizedCongr_mk, refinedJacquetEntrywiseMap_mk, hab]
  rfl

end Jacquet

end Langlands.BaseChange.TwistedLeviPaleyWiener
