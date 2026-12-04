import Langlands.BruhatTits.IntegralModels.RelativeComponentFunctoriality
import Langlands.GroupScheme.IntegralModel.SmoothHomExtensionProof
import Langlands.GroupScheme.IntegralModel.GenericRigidity

/-! # Automorphisms of a smooth fixer model and its neutral component -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option autoImplicit false

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme
open Langlands.BruhatTits.IntegralModels

namespace Langlands.GroupScheme.IntegralModel

variable {R K : Type u} [CommRing R] [IsDomain R] [Field K]
  [Algebra R K] [IsFractionRing R K]
  {H : GroupScheme (Spec (CommRingCat.of K))} {Θ : Type u} [Group Θ]

private theorem action_of_generic_homs (M : IntegralModel R K H) (θ : Θ →* Aut H)
    (φ : ∀ t : Θ, M.Hom M (θ t).asIso.hom) :
    ∃ θM : Θ →* Aut M.group, ∀ t,
      (GroupScheme.baseChange (Spec.algebraMap R K)).map (θM t).asIso.hom ≫
        M.genericIso.hom = M.genericIso.hom ≫ (θ t).asIso.hom := by
  let ψ (t : Θ) : M.Hom M (θ t).asIso.inv := by
    rw [← Iso.symm_hom, ← Aut.inv_asIso, ← map_inv]
    exact φ t⁻¹
  let e (t : Θ) : M.Iso M (θ t).asIso := IntegralModel.Iso.ofHoms (φ t) (ψ t)
  let θM : Θ →* Aut M.group :=
    { toFun := fun t => Aut.of (e t).iso
      map_one' := by
        apply Aut.ext
        apply Iso.ext
        change (e 1).iso.hom = 𝟙 M.group
        apply IntegralModel.hom_eq_of_generic (M := M) (N := M)
        apply (cancel_mono M.genericIso.hom).mp
        rw [CategoryTheory.Functor.map_id, Category.id_comp, (e 1).generic_comm, map_one, Aut.one_asIso,
          Iso.refl_hom, Category.comp_id]
      map_mul' := by
        intro s t
        apply Aut.ext
        apply Iso.ext
        change (e (s * t)).iso.hom = (e t).iso.hom ≫ (e s).iso.hom
        apply IntegralModel.hom_eq_of_generic (M := M) (N := M)
        apply (cancel_mono M.genericIso.hom).mp
        rw [(e (s * t)).generic_comm, map_mul, Aut.mul_asIso, Iso.trans_hom,
          CategoryTheory.Functor.map_comp, Category.assoc, (e s).generic_comm]
        simp only [← Category.assoc, (e t).generic_comm] }
  exact ⟨θM, fun t => (e t).generic_comm⟩

/-- Preservation of the integral points of a full smooth model induces
an action on the neutral model, with the original generic action. -/
def InvariantNeutralModelStatement : Prop :=
  ∀ (D : RelativeComponentModelData R K H)
    (θ : Θ →* Aut H),
    IntegralModel.HasSmoothHomExtension (R := R) (L := K) →
    (∀ t, ∀ h ∈ D.full.integralPoints,
      rationalPoints.map (θ t).asIso.hom h ∈ D.full.integralPoints) →
    ∃ θN : Θ →* Aut D.neutral.group, ∀ t,
      (GroupScheme.baseChange (Spec.algebraMap R K)).map (θN t).asIso.hom ≫
        D.neutral.genericIso.hom = D.neutral.genericIso.hom ≫ (θ t).asIso.hom

/-- Smooth homomorphism extension gives the full-model maps, and the neutral
component factors the composites from the original neutral source. -/
theorem invariantNeutralModel : InvariantNeutralModelStatement (R := R) (H := H) (Θ := Θ) := by
  intro D θ hext hstable
  let φ (t : Θ) : D.full.Hom D.full (θ t).asIso.hom :=
    Classical.choice (hext H H _ D.full D.full D.full_smooth (hstable t))
  let : GeometricallyConnected D.neutral.group.X.hom := D.neutral_geometricallyConnected
  apply action_of_generic_homs D.neutral θ
  intro t
  apply D.toNeutral
  simpa only [Category.id_comp] using D.inclusion.comp (φ t)

end Langlands.GroupScheme.IntegralModel
