import Langlands.GroupScheme.IntegralModel.FixedFieldExtension
import Langlands.GroupScheme.IntegralModel.GenericRigidity
import Langlands.GroupScheme.IntegralModel.SmoothHomExtensionProof

/-! # Lifting an action to a smooth integral model -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme.IntegralModel

variable {R K : Type u} [CommRing R] [IsDomain R] [Field K] [Algebra R K]
    [IsFractionRing R K] {H : GroupScheme (Spec (CommRingCat.of K))}
    {Θ : Type u} [Group Θ]

/-- An action on an integral model inducing the prescribed action on its generic fibre. -/
structure ActionLift (M : IntegralModel R K H) (θ : Θ →* Aut H) where
  action : Θ →* Aut M.group
  generic_comm (t : Θ) :
    (GroupScheme.baseChange (Spec.algebraMap R K)).map (action t).asIso.hom ≫ M.genericIso.hom =
      M.genericIso.hom ≫ (θ t).asIso.hom

/-- Smooth homomorphism extension and generic rigidity lift an action preserving the
integral-point subgroup. -/
theorem nonempty_actionLift_of_stable (M : IntegralModel R K H) (hM : M.IsSmooth)
    (hext : HasSmoothHomExtension (R := R) (L := K)) (θ : Θ →* Aut H)
    (hstable : ∀ t g, g ∈ M.integralPoints →
      rationalPoints.map (θ t).asIso.hom g ∈ M.integralPoints) :
    Nonempty (M.ActionLift θ) := by
  let φ (t : Θ) : M.Hom M (θ t).asIso.hom :=
    Classical.choice (hext H H _ M M hM (hstable t))
  let ψ (t : Θ) : M.Hom M (θ t).asIso.inv := by
    rw [← Iso.symm_hom, ← Aut.inv_asIso, ← map_inv]
    exact φ t⁻¹
  let e (t : Θ) : M.Iso M (θ t).asIso := IntegralModel.Iso.ofHoms (φ t) (ψ t)
  refine ⟨⟨{ toFun := fun t => Aut.of (e t).iso, map_one' := ?_, map_mul' := ?_ },
    fun t => (e t).generic_comm⟩⟩
  · apply Aut.ext
    apply CategoryTheory.Iso.ext
    change (e 1).iso.hom = 𝟙 M.group
    apply IntegralModel.hom_eq_of_generic (M := M) (N := M)
    apply (cancel_mono M.genericIso.hom).mp
    rw [CategoryTheory.Functor.map_id (GroupScheme.baseChange (Spec.algebraMap R K)),
      Category.id_comp, (e 1).generic_comm, map_one, Aut.one_asIso, Iso.refl_hom, Category.comp_id]
  · intro s t
    apply Aut.ext
    apply CategoryTheory.Iso.ext
    change (e (s * t)).iso.hom = (e t).iso.hom ≫ (e s).iso.hom
    apply IntegralModel.hom_eq_of_generic (M := M) (N := M)
    apply (cancel_mono M.genericIso.hom).mp
    rw [(e (s * t)).generic_comm, map_mul, Aut.mul_asIso, Iso.trans_hom,
      Functor.map_comp, Category.assoc, (e s).generic_comm]
    simp only [← Category.assoc, (e t).generic_comm]

end Langlands.GroupScheme.IntegralModel
