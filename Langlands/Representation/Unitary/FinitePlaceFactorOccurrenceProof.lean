import Langlands.Representation.Unitary.FinitePlaceFactorOccurrenceStatement
import Langlands.Representation.Unitary.FixedVectorOccurrence
import Langlands.Global.FinitePlaceGroupBaseChange
import Langlands.Global.FinitePlaceIwasawaLocalInput
import Langlands.Global.FiniteCompletionLocalField
import Langlands.Representation.CuspidalSupport.UniformAdmissibilityProof
import Langlands.BruhatTits.Unipotent.RationalPointCompactOpen

/-!
# An irreducible admissible representation of `G(F_v)` occurs in an irreducible unitary
representation of a group that is the product of the image of `G(F_v)` and its centralizer: proof

The theorem `Langlands.finitePlaceFactorOccurrence` proves
`Langlands.FinitePlaceFactorOccurrenceStatement`.
-/

noncomputable section

universe uF uA uE uH₁ uH₂ uV

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj InnerProductSpace
open Langlands.Global Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology

namespace Langlands.UnitaryOccurrence

section Transport

variable {H₁ : Type uH₁} {H₂ : Type uH₂} [Group H₁] [Group H₂]
variable {V : Type uV} [AddCommGroup V] [Module ℂ V]

/-- Irreducibility is preserved by pulling back along a group isomorphism. -/
theorem isIrreducible_comp (f : H₁ ≃* H₂) {ρ : Representation ℂ H₂ V}
    (hρ : ρ.IsIrreducible) : Representation.IsIrreducible (ρ.comp f.toMonoidHom) := by
  let e : Subrepresentation (ρ.comp f.toMonoidHom) ≃o Subrepresentation ρ :=
    { toFun := fun Z => ⟨Z.toSubmodule, fun h v hv => by
        have hmem : ρ (f (f.symm h)) v ∈ Z.toSubmodule := Z.apply_mem_toSubmodule (f.symm h) hv
        rwa [MulEquiv.apply_symm_apply] at hmem⟩
      invFun := fun Z => ⟨Z.toSubmodule, fun g v hv => Z.apply_mem_toSubmodule (f g) hv⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }
  exact e.isSimpleOrder_iff.mpr hρ

variable [TopologicalSpace H₁] [TopologicalSpace H₂]

/-- Admissibility is preserved by pulling back along an isomorphism of topological groups. -/
theorem isAdmissible_comp (f : H₁ ≃ₜ* H₂) {ρ : Representation ℂ H₂ V}
    (hρ : IsAdmissible ρ) : IsAdmissible (ρ.comp f.toMulEquiv.toMonoidHom) := by
  obtain ⟨hsm, hfin⟩ := hρ
  refine ⟨fun v => ?_, fun K => ?_⟩
  · obtain ⟨K, hK⟩ := hsm v
    exact ⟨K.comap f.toMulEquiv.toMonoidHom f.continuous, fun k => hK ⟨f k, k.2⟩⟩
  · let K₂ : OpenSubgroup H₂ := K.comap f.symm.toMulEquiv.toMonoidHom f.symm.continuous
    have heq : fixedVectors (ρ.comp f.toMulEquiv.toMonoidHom) K.toSubgroup =
        fixedVectors ρ K₂.toSubgroup := by
      ext v
      simp only [fixedVectors, Representation.mem_invariants]
      constructor
      · intro hv h
        have hfix := hv ⟨f.symm h, h.2⟩
        change ρ (f (f.symm h)) v = v at hfix
        rwa [ContinuousMulEquiv.apply_symm_apply] at hfix
      · intro hv k
        have hk : f.symm (f k) ∈ K := by
          rw [ContinuousMulEquiv.symm_apply_apply]
          exact k.2
        exact hv ⟨f k, hk⟩
    rw [heq]
    exact hfin K₂

end Transport

end Langlands.UnitaryOccurrence

namespace Langlands

open UnitaryOccurrence

/-- **Occurrence of an irreducible admissible representation of `G(F_v)` in an irreducible
unitary representation of a group that is the product of the image of `G(F_v)` and its
centralizer.** -/
theorem finitePlaceFactorOccurrence : FinitePlaceFactorOccurrenceStatement.{uF, uA, uE} := by
  intro F _ _ G _ _ hG v _ A _ E _ _ _ _ π incl hunit hcont hdecomp hirr
  let := FiniteCompletion.valuativeRel v
  have := FiniteCompletion.isNonarchimedeanLocalField v
  have hG' := FinitePlaceGroupPoints.baseChanged_isConnectedReductive F G hG v
  have : IsAffineHom (FinitePlaceGroupPoints.baseChangedGroup F G v).X.hom := hG'.isAffineHom
  have : IsAffine (FinitePlaceGroupPoints.baseChangedGroup F G v).X.left :=
    isAffine_of_isAffineHom (FinitePlaceGroupPoints.baseChangedGroup F G v).X.hom
  have : LocallyOfFiniteType (FinitePlaceGroupPoints.baseChangedGroup F G v).X.hom := by
    change LocallyOfFiniteType (pullback.snd G.X.hom (Spec.algebraMap F (FiniteCompletion F v)))
    infer_instance
  let R := rationalPoints (FinitePlaceGroupPoints.baseChangedGroup F G v)
  let : TopologicalSpace R := rationalPointTopology (FiniteCompletion F v)
    (FinitePlaceGroupPoints.baseChangedGroup F G v).X
  have : IsTopologicalGroup R := rationalPoint_isTopologicalGroup (FiniteCompletion F v)
    (FinitePlaceGroupPoints.baseChangedGroup F G v)
  let e : R ≃ₜ* PlaceGroupPoints F G (.inr v) :=
    FinitePlaceGroupPoints.baseChangeContinuousMulEquiv F G v
  -- the three inputs about `G(F_v)`, on the rational points of the base change
  have h1 := ((Topology.LocallyProfiniteProof.vanDantzig R).mp
    (BruhatTits.rationalPoint_isLocallyProfinite (FiniteCompletion F v)
      (FinitePlaceGroupPoints.baseChangedGroup F G v))).2
  have h2 : ∀ K : OpenSubgroup R, IsCompact (K : Set R) → ∃ c : ℕ,
      ∀ (W : Type uE) [AddCommGroup W] [Module ℂ W] (σ : Representation ℂ R W),
        IsSmooth σ → σ.IsIrreducible → Module.rank ℂ (fixedVectors σ K.toSubgroup) ≤ c := by
    intro K hK
    obtain ⟨c, hc⟩ := CuspidalSupport.uniformAdmissibilityStatements.{uF, uE}.1
      (FiniteCompletion F v) (FinitePlaceGroupPoints.baseChangedGroup F G v) hG' K hK
    exact ⟨c, fun W _ _ σ hσ hσirr => hc (SmoothRep.of σ hσ) hσirr⟩
  have h3 : ∀ (W : Type uE) [AddCommGroup W] [Module ℂ W] (σ : Representation ℂ R W),
      IsSmooth σ → σ.IsIrreducible → IsAdmissible σ := by
    intro W _ _ σ hσ hσirr
    exact CuspidalSupport.rationalPointsIrreducibleAdmissible.{uF, uE} (FiniteCompletion F v)
      (FinitePlaceGroupPoints.baseChangedGroup F G v) hG' (SmoothRep.of σ hσ) hσirr
  -- the unitary representation of the rational points and the commuting operators
  let π₁ : R →* (E →L[ℂ] E) := (π.comp incl).comp e.toMulEquiv.toMonoidHom
  have hunit₁ : ∀ g x y, ⟪π₁ g x, π₁ g y⟫_ℂ = ⟪x, y⟫_ℂ := fun g x y => hunit _ x y
  have hcont₁ : ∀ x, Continuous fun g => π₁ g x := fun x => (hcont x).comp e.continuous
  let C : Set (E →L[ℂ] E) := {T | ∃ c : A, (∀ y', incl y' * c = c * incl y') ∧ T = π c}
  have hC : ∀ T ∈ C, ∀ g, T * π₁ g = π₁ g * T := by
    rintro _ ⟨c, hc, rfl⟩ g
    change π c * π (incl (e g)) = π (incl (e g)) * π c
    rw [← map_mul, ← map_mul, hc]
  have hCstar : ∀ T ∈ C, star T ∈ C := by
    rintro _ ⟨c, hc, rfl⟩
    refine ⟨c⁻¹, fun y' => (show Commute (incl y') c from hc y').inv_right, ?_⟩
    rw [ContinuousLinearMap.star_eq_adjoint, eq_comm, ContinuousLinearMap.eq_adjoint_iff]
    intro x y
    rw [inner_map_left hunit, inv_inv]
  have hirr₁ : ∀ Q : Submodule ℂ E, IsClosed (Q : Set E) → (∀ g, ∀ x ∈ Q, π₁ g x ∈ Q) →
      (∀ T ∈ C, ∀ x ∈ Q, T x ∈ Q) → Q = ⊥ ∨ Q = ⊤ := by
    intro Q hQ hQg hQC
    refine hirr Q hQ fun a x hx => ?_
    obtain ⟨y, c, rfl, hc⟩ := hdecomp a
    have hcx : π c x ∈ Q := hQC _ ⟨c, hc, rfl⟩ x hx
    have hycx := hQg (e.symm y) _ hcx
    change π (incl (e (e.symm y))) (π c x) ∈ Q at hycx
    rw [ContinuousMulEquiv.apply_symm_apply] at hycx
    rw [map_mul]
    exact hycx
  obtain ⟨V, _, _, ρ, hadm, hρirr, j, hj0, hj⟩ :=
    exists_admissible_occurrence h1 h2 h3 hunit₁ hcont₁ C hC hCstar hirr₁
  refine ⟨V, inferInstance, inferInstance, ρ.comp e.symm.toMulEquiv.toMonoidHom,
    isAdmissible_comp e.symm hadm, isIrreducible_comp e.symm.toMulEquiv hρirr, j, hj0,
    fun y x => ?_⟩
  have hjy := hj (e.symm y) x
  change j (ρ (e.symm y) x) = π (incl y) (j x)
  rw [hjy]
  change π (incl (e (e.symm y))) (j x) = _
  rw [ContinuousMulEquiv.apply_symm_apply]

end Langlands
