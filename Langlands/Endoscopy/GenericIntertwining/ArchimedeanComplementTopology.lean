import Langlands.Endoscopy.GenericIntertwining.ArchimedeanOppositeProduct
import Langlands.Analysis.Local.QuotientRightShear
import Mathlib.Topology.Algebra.Group.OpenMapping

/-! # The topology of opposite representatives -/

noncomputable section
set_option autoImplicit false

open Langlands.LinearLieGroup Langlands.RealReductive
open scoped _root_.Topology

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

universe u v

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.WeylLift

open QuotientIntegration

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P Q : ParabolicPair R} (w : WeylLift P Q)

theorem isClosed_intersection : IsClosed (w.intersection : Set (radical Q)) := by
  have h : IsClosed (radical P : Set G) := by
    rw [radical, P.coverN_id]
    exact P.isClosed_nilradicalSubgroup
  exact h.preimage (show Continuous (fun x : radical Q => w.rep⁻¹ * (x : G) * (w.rep⁻¹)⁻¹)
    from (continuous_const.mul continuous_subtype_val).mul continuous_const)

theorem isClosed_complement : IsClosed (w.complement : Set (radical Q)) := by
  have h : IsClosed (P.coverNbar (MonoidHom.id G) : Set G) := by
    rw [P.coverNbar_id]
    exact P.oppositePair.isClosed_nilradicalSubgroup
  exact h.preimage (show Continuous (fun x : radical Q => w.rep⁻¹ * (x : G) * (w.rep⁻¹)⁻¹)
    from (continuous_const.mul continuous_subtype_val).mul continuous_const)

theorem locallyCompact_radical (Q : ParabolicPair R) : LocallyCompactSpace (radical Q) := by
  have := R.locallyCompactSpace
  rw [radical, Q.coverN_id]
  exact Q.isClosed_nilradicalSubgroup.locallyCompactSpace

theorem locallyCompact_complement : LocallyCompactSpace w.complement := by
  have := locallyCompact_radical Q
  exact w.isClosed_complement.locallyCompactSpace

theorem secondCountable_complement : SecondCountableTopology w.complement := by
  have := R.secondCountableTopology
  have : SecondCountableTopology (radical Q) :=
    inferInstanceAs (SecondCountableTopology ↥(radical Q : Set G))
  exact inferInstanceAs (SecondCountableTopology ↥(w.complement : Set (radical Q)))

theorem hausdorff_domain : T2Space w.domain := by
  have := R.t2Space
  exact leftQuotient_t2Space w.intersection w.isClosed_intersection

theorem locallyCompact_domain : LocallyCompactSpace w.domain := by
  have := locallyCompact_radical Q
  exact leftQuotient_locallyCompactSpace w.intersection

theorem countableBase_domain : SecondCountableTopology w.domain := by
  have := R.secondCountableTopology
  have : SecondCountableTopology (radical Q) :=
    inferInstanceAs (SecondCountableTopology ↥(radical Q : Set G))
  exact Topology.IsOpenQuotientMap.secondCountableTopology
    (leftQuotient_isOpenQuotientMap w.intersection)

theorem open_complementEquiv (hw : w.HasOppositeRepresentatives) :
    IsOpenMap (w.complementEquiv hw) := by
  have := w.locallyCompact_complement
  have := w.secondCountable_complement
  have := w.hausdorff_domain
  have := w.locallyCompact_domain
  let act : MulAction w.complement w.domain := {
    smul u x := rightTranslate w.intersection (u.val)⁻¹ x
    one_smul x := by
      change rightTranslate w.intersection (1 : radical Q)⁻¹ x = x
      simp
    mul_smul u v x := by
      change rightTranslate w.intersection (u.val * v.val)⁻¹ x =
        rightTranslate w.intersection u.val⁻¹ (rightTranslate w.intersection v.val⁻¹ x)
      rw [rightTranslate_mul, mul_inv_rev] }
  have : ContinuousSMul w.complement w.domain := by
    constructor
    exact continuous_snd.comp ((rightShear w.intersection).continuous.comp
      ((continuous_subtype_val.comp continuous_fst).inv.prodMk continuous_snd))
  have : MulAction.IsPretransitive w.complement w.domain := by
    constructor
    intro x y
    obtain ⟨u, rfl⟩ := (w.complement_bijective hw).2 x
    obtain ⟨v, rfl⟩ := (w.complement_bijective hw).2 y
    refine ⟨v⁻¹ * u, ?_⟩
    change (Quotient.mk _ (u.val * (v⁻¹ * u).val⁻¹) : w.domain) = Quotient.mk _ v.val
    simp
  let x : w.domain := Quotient.mk _ (1 : radical Q)
  have e : ⇑(w.complementEquiv hw) = (fun u : w.complement => u • x) ∘ Inv.inv := by
    funext u
    change (Quotient.mk _ u.val : w.domain) = Quotient.mk _ (1 * (u⁻¹).val⁻¹)
    simp
  rw [e]
  exact (isOpenMap_smul_of_sigmaCompact x).comp (isOpenMap_inv _)

/-- The complementary subgroup parametrizes the left quotient homeomorphically. -/
def complementHomeomorph (hw : w.HasOppositeRepresentatives) : w.complement ≃ₜ w.domain :=
  (w.complementEquiv hw).toHomeomorphOfContinuousOpen
    ((leftQuotient_isOpenQuotientMap w.intersection).continuous.comp continuous_subtype_val)
    (w.open_complementEquiv hw)

theorem complementHomeomorph_apply (hw : w.HasOppositeRepresentatives) (u : w.complement) :
    w.complementHomeomorph hw u = Quotient.mk _ u.val := rfl

theorem complementHomeomorph_mul (hw : w.HasOppositeRepresentatives) (u v : w.complement) :
    w.complementHomeomorph hw (u * v) =
      rightTranslate w.intersection v.val (w.complementHomeomorph hw u) := rfl

end Langlands.Endoscopy.GenericIntertwining.SmoothModel.WeylLift
