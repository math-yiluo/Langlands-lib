import Langlands.BaseChange.ParabolicInductionSupportAutomorphism
import Langlands.BaseChange.ProductLeviRestrictionAutomorphism
import Langlands.Representation.Parabolic.InductionFactorMatchingProof
import Mathlib.LinearAlgebra.Isomorphisms

/-! # The entrywise intertwiner on normalized induction inside a product Levi -/

noncomputable section

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000

namespace Langlands.PadicField.TopologicalData

open CategoryTheory
open GeneralLinear Geometric Induction BaseChange

universe u v z

variable {F : Type u} [Field F] [TopologicalSpace F]
  {p : ℕ} [Fact p.Prime] {D : PadicField.{v} p} [Algebra F D.Carrier]
  (T : D.TopologicalData) {n : ℕ} (B : BlockShape n) (Q : BlockRefinement B)

local notation "E" => D.Carrier
local notation "H" => B.flatten Q
set_option quotPrecheck false in
local notation "I" => SmoothRep.pullbackFunctor (flattenedLeviEquivContinuous E B Q).symm ⋙
  T.normalizedRefinedInductionFunctor B Q

/-- The normalized inner intertwiner descends from ambient induction and acts
on sections by precomposition with the inverse automorphism and application of
the coefficient intertwiner. -/
theorem exists_productLeviInductionSigmaEquiv :
    letI := T.topology
    letI := T.valuativeRel
    letI := T.localField
    ∀ [IsModuleTopology F E] (σ : E ≃ₐ[F] E)
      (A : SmoothRep.{0, v, z} ℂ ((H).Levi E))
      (c : A.representation.Equiv (A.representation.comp (leviAut σ H).toMonoidHom)),
      ∃ e : ((I).obj A).representation.Equiv
          (((I).obj A).representation.comp (leviAut σ B).toMonoidHom),
        ∀ (f : (I).obj A) (m : B.Levi E),
          Induction.eval _ _ (e f) (leviAut σ B m) = c (Induction.eval _ _ f m) := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  intro _ σ A c
  let r := productLeviRestrictionMap T B Q A
  let a := T.parabolicInductionSigmaEquiv H σ A c
  have hr : Function.Surjective r := productLeviRestrictionMap_surjective T B Q A
  have h (f) (m : B.Levi E) :
      Induction.eval _ _ (r (a f)) (leviAut σ B m) = c (Induction.eval _ _ (r f) m) :=
    T.productLeviRestrictionMap_eval_entrywise B Q σ A A c.toIntertwiningMap f (a f)
      (T.parabolicInductionSigmaEquiv_eval H σ A c f) m
  have hker : LinearMap.ker r ≤ LinearMap.ker (r.comp a.toLinearMap) := by
    intro f hf
    change r (a f) = 0
    apply (Induction.smoothFunctions_eq_zero_iff _ _ _).2
    intro m
    obtain ⟨m, rfl⟩ := (leviAut σ B).surjective m
    have hf' : r f = 0 := hf
    rw [h, hf']
    exact map_zero c
  let d := r.liftOfSurjective hr ⟨r.comp a.toLinearMap, hker⟩
  have hd (f) : d (r f) = r (a f) := LinearMap.equivOfSurjective_apply hr hker
  have he (f : (I).obj A) (m : B.Levi E) :
      Induction.eval _ _ (d f) (leviAut σ B m) = c (Induction.eval _ _ f m) := by
    obtain ⟨g, rfl⟩ := hr f
    rw [hd]
    exact h g m
  have hbij : Function.Bijective d := by
    constructor
    · intro f f' hff'
      apply Induction.smoothFunctions_ext
      intro m
      exact c.injective ((he f m).symm.trans
        ((congrArg (fun x => Induction.eval _ _ x (leviAut σ B m)) hff').trans (he f' m)))
    · intro f
      obtain ⟨g, rfl⟩ := hr f
      exact ⟨r (a.symm g), (hd _).trans (congrArg r (a.apply_symm_apply g))⟩
  have hact (g : B.Levi E) :
      d.comp (((I).obj A).representation g) =
        (((I).obj A).representation (leviAut σ B g)).comp d := by
    apply LinearMap.ext
    intro f
    apply Induction.smoothFunctions_ext
    intro m
    obtain ⟨m, rfl⟩ := (leviAut σ B).surjective m
    change Induction.eval _ _ (d (((I).obj A).representation g f)) (leviAut σ B m) =
      Induction.eval _ _ (d f) (leviAut σ B m * leviAut σ B g)
    rw [← map_mul, he, he]
    rfl
  exact ⟨Representation.Equiv.mk (LinearEquiv.ofBijective d hbij) hact, he⟩

end Langlands.PadicField.TopologicalData
