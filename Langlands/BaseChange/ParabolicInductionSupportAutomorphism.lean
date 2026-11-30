import Langlands.BaseChange.ParabolicOrbitAutomorphism
import Langlands.BaseChange.TwistedCharacter.GLInducedTest
import Langlands.Representation.Geometric.ParabolicSupportFiltration

/-! # Entrywise transport of parabolic induction support -/

noncomputable section

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

namespace Langlands.PadicField.TopologicalData

open GeneralLinear Geometric Induction BaseChange

universe u v z

variable {F : Type u} [Field F] [TopologicalSpace F]
  {p : ℕ} [Fact p.Prime] {D : PadicField.{v} p} [Algebra F D.Carrier]
  (T : D.TopologicalData) {n : ℕ} (B : BlockShape n)

local notation "E" => D.Carrier
local notation "I" => T.normalizedParabolicInductionFunctor B

/-- The usual normalized σ-intertwiner expressed on the value of the
parabolic induction functor for the selected p-adic realization. -/
def parabolicInductionSigmaEquiv :
    letI := T.topology
    ∀ [IsModuleTopology F E] (σ : E ≃ₐ[F] E)
      (A : SmoothRep.{0, v, z} ℂ (B.Levi E)),
      A.representation.Equiv (A.representation.comp (leviAut σ B).toMonoidHom) →
      ((I).obj A).representation.Equiv
        (((I).obj A).representation.comp (entrywiseAut σ n).toMonoidHom) := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  intro _ σ A c
  exact normalizedParabolicSigmaIntertwiner σ B A.representation c

theorem parabolicInductionSigmaEquiv_eval :
    letI := T.topology
    ∀ [IsModuleTopology F E] (σ : E ≃ₐ[F] E)
      (A : SmoothRep.{0, v, z} ℂ (B.Levi E))
      (c : A.representation.Equiv (A.representation.comp (leviAut σ B).toMonoidHom))
      (f : (I).obj A) (g : GeneralLinear n E),
      eval _ _ (T.parabolicInductionSigmaEquiv B σ A c f) (entrywiseAut σ n g) =
        c (eval _ _ f g) := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  intro _ σ A c f g
  change c (eval _ _ f ((entrywiseAut σ n).symm (entrywiseAut σ n g))) = c (eval _ _ f g)
  rw [MulEquiv.symm_apply_apply]

variable (C : BlockShape n) {m : ℕ} (s : letI := T.topology
  OrderedDoubleCosets (B.parabolic D.Carrier) (C.parabolic D.Carrier) m)

/-- Pointwise entrywise transport preserves every support step if the
ordering uses permutation representatives. -/
theorem parabolicInductionSupport_mem_entrywise :
    letI := T.topology
    letI := T.valuativeRel
    letI := T.localField
    let t := parabolicInductionSupportFiltration.{v, z} T B C s
    ∀ [IsModuleTopology F E] (σ : E ≃ₐ[F] E)
      (w : Fin m → Equiv.Perm (Fin n)) (_hw : ∀ j, s.representative j = permutation n E (w j))
      (i : Fin (m + 1)) (A A' : SmoothRep.{0, v, z} ℂ (B.Levi E))
      (c : A →ₗ[ℂ] A') (f : (t.step i).representation A) (f' : (I).obj A'),
      (∀ g : GeneralLinear n E, eval _ _ f' (entrywiseAut σ n g) = c (eval _ _ f.val g)) →
      f' ∈ (t.step i).obj A' := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  intro t _ σ w hw i A A' c f f' hf
  let α := entrywiseContinuousAut σ n
  have hfix (j : Fin m) : α (s.representative j) = s.representative j := by
    change entrywiseAut σ n (s.representative j) = s.representative j
    rw [hw, entrywiseAut_permutation]
  exact s.support_of_eval_transport α (entrywiseAut_mem_parabolic_iff σ B)
    (entrywiseAut_mem_parabolic_iff σ C) c hfix i f.val f' hf f.property

end Langlands.PadicField.TopologicalData
