import Langlands.BruhatTits.IntegralModels.FacetRootDatum
import Langlands.GroupScheme.Rational.SplitTorusHomBaseChange
import Langlands.GroupScheme.IntegralModel.GenericRigidity

/-! # Specializing real cocharacters through a common integral split torus -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option autoImplicit false

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry TensorProduct
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace

namespace Langlands.BruhatTits.IntegralModels.IntegralTorusData

variable {R K : Type u} [CommRing R] [IsDomain R] [IsLocalRing R]
  [Field K] [Algebra R K] [IsFractionRing R K]
  {G : GroupScheme (Spec (CommRingCat.of K))}
  {D : RelativeComponentModelData R K G}
  {S T : CommGroupScheme (Spec (CommRingCat.of K))}
  {s : S.toGrp ⟶ G} {t : T.toGrp ⟶ G}
  (A : IntegralTorusData D S s) (B : IntegralTorusData D T t)

local notation "bκ" => IntegralModel.residueBaseMap R
local notation "bK" => Spec.algebraMap R K

/-- Real scalar extension of the specialization through a split integral torus. -/
def realCocharacterSpecialization (hA : IsSplitTorus A.torus.toGrp) : V S ≃ₗ[ℝ] V A.specialFibre :=
  LinearEquiv.baseChange ℤ ℝ _ _ (A.cocharacterSpecialization hA).toIntLinearEquiv

@[simp] theorem realCocharacterSpecialization_tmul
    (hA : IsSplitTorus A.torus.toGrp) (r : ℝ) (ν : cocharacterLattice S) :
    A.realCocharacterSpecialization hA (r ⊗ₜ[ℤ] ν) =
      r ⊗ₜ[ℤ] A.cocharacterSpecialization hA ν := rfl

/-- Specialization of characters and real cocharacters preserves evaluation. -/
theorem eval_realCocharacterSpecialization (hA : IsSplitTorus A.torus.toGrp)
    (χ : characterLattice S) (w : V S) :
    eval A.specialFibre (A.characterSpecialization hA χ) (A.realCocharacterSpecialization hA w) =
      eval S χ w := by
  induction w using TensorProduct.inductionOn with
  | tmul r ν => rw [realCocharacterSpecialization_tmul, eval_tmul, eval_tmul,
      A.latticePairing_specialization]
  | add x y hx hy => simp only [map_add, hx, hy]

omit [IsLocalRing R] in
/-- A factorization on generic split tori extends to the given integral split
tori and preserves their maps into the model. -/
theorem exists_integralFactor (hA : IsSplitTorus A.torus.toGrp) (hB : IsSplitTorus B.torus.toGrp)
    (f : S ⟶ T) (hf : CommGroupScheme.groupHom f ≫ t = s) :
    ∃ r : A.torus ⟶ B.torus, CommGroupScheme.groupHom r ≫ B.inclusion = A.inclusion ∧
      (GroupScheme.baseChange bK).map (CommGroupScheme.groupHom r) ≫ B.genericIso.hom =
        A.genericIso.hom ≫ CommGroupScheme.groupHom f := by
  have hchar : Function.Surjective (fun χ : A.torus.toGrp ⟶ (Gm (Spec (CommRingCat.of R))).toGrp =>
      (GroupScheme.baseChange bK).map χ ≫ (Gm.baseChangeIso bK).hom) := by
    intro χ
    obtain ⟨ψ, hψ⟩ := (hA.characterLattice_baseChange_bijective bK A.torus).surjective
      (Additive.ofMul χ)
    exact ⟨CommGroupScheme.groupHom ψ, congrArg CommGroupScheme.groupHom hψ⟩
  obtain ⟨r, hr⟩ := hB.hom_baseChange_surjective_of_characterSurjective bK hchar
    (A.genericIso.hom ≫ CommGroupScheme.groupHom f ≫ B.genericIso.inv)
  have hG : (GroupScheme.baseChange bK).map r ≫ B.genericIso.hom =
      A.genericIso.hom ≫ CommGroupScheme.groupHom f := by
    rw [show (GroupScheme.baseChange bK).map r = _ from hr]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  refine ⟨Additive.ofMul r, ?_, hG⟩
  let : Smooth A.torus.toGrp.X.hom := hA.smooth
  apply Grp.hom_ext
  apply Langlands.AbelianScheme.genericFibre_map_injective K
  have eq : (GroupScheme.baseChange bK).map (r ≫ B.inclusion) =
      (GroupScheme.baseChange bK).map A.inclusion := by
    apply (cancel_mono D.neutral.genericIso.hom).mp
    rw [CategoryTheory.Functor.map_comp, Category.assoc, B.generic_comm, ← Category.assoc, hG,
      Category.assoc, hf, A.generic_comm]
  exact congrArg (fun q => q.hom.hom) eq

/-- The generic-to-special map intertwines any two split-torus homomorphisms
induced by the same integral homomorphism. -/
theorem realCocharacterSpecialization_comp_apply
    (hA : IsSplitTorus A.torus.toGrp) (hB : IsSplitTorus B.torus.toGrp)
    (r : A.torus ⟶ B.torus) (f : S ⟶ T)
    (hf : (GroupScheme.baseChange bK).map (CommGroupScheme.groupHom r) ≫ B.genericIso.hom =
      A.genericIso.hom ≫ CommGroupScheme.groupHom f)
    (w : V S) :
    B.realCocharacterSpecialization hB (cocharacterMapReal f w) =
      cocharacterMapReal ((CommGroupScheme.baseChange bκ).map r)
        (A.realCocharacterSpecialization hA w) := by
  let eA := CommGroupScheme.isoOfGroupIso (T := (CommGroupScheme.baseChange bK).obj A.torus)
    (U := S) A.genericIso
  let eB := CommGroupScheme.isoOfGroupIso (T := (CommGroupScheme.baseChange bK).obj B.torus)
    (U := T) B.genericIso
  have h : (CommGroupScheme.baseChange bK).map r ≫ eB.hom = eA.hom ≫ f :=
    congrArg Additive.ofMul hf
  induction w using TensorProduct.inductionOn with
  | tmul c ν =>
    obtain ⟨mu, rfl⟩ := (A.genericCocharacterEquiv hA).surjective ν
    have hgen : B.genericCocharacterEquiv hB (mu ≫ r) = A.genericCocharacterEquiv hA mu ≫ f := by
      rw [genericCocharacterEquiv, genericCocharacterEquiv, AddEquiv.trans_apply,
        AddEquiv.trans_apply, cocharacterLattice.congr_apply, cocharacterLattice.congr_apply,
        cocharacterLattice.baseChangeEquiv_apply, cocharacterLattice.baseChangeEquiv_apply,
        cocharacterLattice.baseChange_comp, Category.assoc]
      change cocharacterLattice.baseChange bK _ mu ≫ (CommGroupScheme.baseChange bK).map r ≫ eB.hom =
        (cocharacterLattice.baseChange bK _ mu ≫ eA.hom) ≫ f
      rw [h, Category.assoc]
    rw [cocharacterMapReal_tmul, ← hgen, realCocharacterSpecialization_tmul,
      realCocharacterSpecialization_tmul, cocharacterMapReal_tmul]
    simp only [cocharacterSpecialization, AddEquiv.trans_apply, AddEquiv.symm_apply_apply,
      specialCocharacterEquiv, cocharacterLattice.baseChangeEquiv_apply,
      cocharacterLattice.baseChange_comp]
  | add x y hx hy => simp only [map_add, hx, hy]

end Langlands.BruhatTits.IntegralModels.IntegralTorusData
