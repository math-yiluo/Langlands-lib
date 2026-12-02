import Langlands.Representation.Aubert.General.Parabolic
import Langlands.Representation.Induction.ClosedSemidirect

/-!
# Closed Levi decompositions as semidirect decompositions

A closed Levi triple and a semidirect decomposition of the same subgroups have
the same projection `P → M`. When the radical character is trivial and `U` is
unimodular, the inducing representations of `P` agree and the normalized
inductions are isomorphic by the identity on functions.
-/

noncomputable section

open CategoryTheory

namespace Langlands.ClosedSemidirect

universe uG uV

namespace Triple

variable {G : Type uG} [Group G] [TopologicalSpace G] (T : Triple G)
  (d : Aubert.General.IsSemidirectDecomposition T.P T.M T.U)

/-- The projection of the semidirect decomposition is the projection of the triple. -/
theorem isSemidirectDecomposition_projection_apply (p : T.P) :
    d.projection p = T.projection p := by
  rw [Aubert.General.IsSemidirectDecomposition.projection_eq_iff]
  obtain ⟨⟨u, m⟩, rfl⟩ := T.combine_bijective.surjective p
  change ((T.projection (T.combine u m) : T.M) : G)⁻¹ * ((u : G) * m) ∈ T.U
  rw [T.projection_combine]
  have hm := T.normalizes (T.M.inv_mem m.2)
  have h := (Subgroup.mem_normalizer_iff.mp hm (u : G)).mp u.2
  simpa [mul_assoc] using h

theorem isSemidirectDecomposition_projection :
    d.projection = T.projection :=
  MonoidHom.ext (T.isSemidirectDecomposition_projection_apply d)

end Triple

namespace Character

variable {G : Type uG} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] {T : Triple G} (χ : Character T)

omit [LocallyCompactSpace G] [NonarchimedeanGroup G] in
/-- A trivial radical character inflates to the trivial character of `P`. -/
theorem inflation_eq_one (hθ : χ.theta = 1) : χ.inflation = 1 := by
  ext p
  change (χ.theta (T.decomposition p).1 : ℂ) = 1
  rw [hθ]
  rfl

/-- For a trivial radical character and a unimodular radical, the inducing representation of
normalized induction is the inducing representation of `Aubert.General`. -/
theorem inducingRepresentation_eq (d : Aubert.General.IsSemidirectDecomposition T.P T.M T.U)
    (hθ : χ.theta = 1)
    (hδ : Aubert.General.IsUnimodularModulus T.U T.closed_U) (A : SmoothRep.{0, uG, uV} ℂ T.M) :
    χ.inducingRepresentation A.representation =
      Aubert.General.inducingRepresentation d T.closed_U A := by
  have hχ := Aubert.General.closedHalfCharacter_eq_comp_projection d T.closed_U hδ
  rw [T.isSemidirectDecomposition_projection d] at hχ
  apply MonoidHom.ext
  intro p
  apply LinearMap.ext
  intro v
  change ((χ.inflation p : ℂ) * (T.halfModulus (T.projection p) : ℂ)) •
      A.representation (T.projection p) v =
    ((HaarModulus.closedHalfCharacter T.U T.closed_U T.P d.le_normalizer p : ℂˣ) : ℂ) •
      A.representation (d.projection p) v
  rw [hχ, T.isSemidirectDecomposition_projection d, χ.inflation_eq_one hθ]
  simp only [MonoidHom.one_apply, Units.val_one, one_mul, MonoidHom.comp_apply]
  rfl

/-- For a trivial radical character and a unimodular radical, normalized induction of the
triple and normalized parabolic induction of the semidirect decomposition are isomorphic, by
the identity on induced functions. -/
def normalizedInductionIso (d : Aubert.General.IsSemidirectDecomposition T.P T.M T.U)
    (hθ : χ.theta = 1)
    (hδ : Aubert.General.IsUnimodularModulus T.U T.closed_U) (A : SmoothRep.{0, uG, uV} ℂ T.M) :
    χ.normalizedInductionFunctor.obj A ≅
      (Aubert.General.normalizedInductionFunctor d T.closed_U).obj A where
  hom := SmoothRep.ofHom (Induction.smoothInducedMap T.P
    (Aubert.General.intertwiningOfEq (χ.inducingRepresentation_eq d hθ hδ A)))
  inv := SmoothRep.ofHom (Induction.smoothInducedMap T.P
    (Aubert.General.intertwiningOfEq (χ.inducingRepresentation_eq d hθ hδ A).symm))
  hom_inv_id := by
    ext f
    rfl
  inv_hom_id := by
    ext f
    rfl

end Character

end Langlands.ClosedSemidirect
