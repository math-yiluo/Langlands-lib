import Langlands.GroupScheme.AlgebraicFundamentalGroupMapProof
import Langlands.GroupScheme.Torus.LatticeGaloisContinuityProof
import Langlands.GaloisCohomology.Global.Localization
import Langlands.Cohomology.Profinite.Cup.Corestriction
import Mathlib.Analysis.Complex.Basic

/-! # Global cohomology of the dual centre in character coordinates -/

noncomputable section

namespace Langlands.Stabilization.Singular

open _root_.AlgebraicGeometry _root_.CategoryTheory GroupScheme
open GroupScheme.AlgebraicFundamentalGroup Galois GaloisCohomology ProfiniteCohomology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {F : Type} [Field F] [NumberField F]
  {G H : GroupScheme (Spec (CommRingCat.of F))}

local notation "K" => AlgebraicClosure F
local notation "Γ" => (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)

/-- Complex points of the dual centre in additive notation. Galois acts by
inverse precomposition on characters of the integral fundamental group. -/
def dualCentreRep (hG : IsConnectedReductive G) : Rep.{0} ℤ Γ :=
  Rep.of ((fundamentalGroupGalois F G K hG).linHom
    (Representation.trivial ℤ Γ (Additive ℂˣ)))

/-- An open subgroup fixes the entire character module, hence every complex point. -/
instance dualCentreSmooth (hG : IsConnectedReductive G) : IsSmoothRep (dualCentreRep hG) := by
  let a := chosenChoice F G hG
  obtain ⟨L, hL, hfix⟩ := torusLatticeGaloisContinuity F K a.torus
    (isSplitTorus_baseChange_of_isSepClosure a.torus a.isMaximal.1)
  refine ⟨fun z => ⟨⟨L.fixingSubgroup, L.fixingSubgroup_isOpen⟩, fun σ => ?_⟩⟩
  have hσ := (hfix σ.val⁻¹ ((IntermediateField.mem_fixingSubgroup_iff L σ.val⁻¹).mp
    (L.fixingSubgroup.inv_mem σ.property))).2
  have htriv : a.galoisRepresentation K σ.val⁻¹ = 1 := by
    apply LinearMap.ext
    intro x
    obtain ⟨ν, rfl⟩ := (a.corootImage K).mkQ_surjective x
    change a.projection K (cocharacterLattice.galoisRepresentation F K a.torus σ.val⁻¹ ν) = _
    rw [hσ]
    rfl
  change (z : a.atChoice K →ₗ[ℤ] Additive ℂˣ) ∘ₗ a.galoisRepresentation K σ.val⁻¹ = z
  rw [htriv]
  rfl

/-- Restriction of dual characters along the induced map on fundamental groups. -/
def dualCentreMap (hG : IsConnectedReductive G) (hH : IsConnectedReductive H) (f : G ⟶ H) :
    dualCentreRep hH ⟶ dualCentreRep hG :=
  Rep.ofHom {
    toLinearMap := LinearMap.lcomp ℤ (Additive ℂˣ) (fundamentalGroupMap F K G H hG hH f)
    isIntertwining' := fun σ => by
      apply LinearMap.ext
      intro z
      apply LinearMap.ext
      intro x
      exact congrArg (fun y => z y) (((algebraicFundamentalGroupMap F K G H hG hH
        (chosenChoice F G hG) (chosenChoice F H hH) f).2.2.1 σ⁻¹ x).symm) }

/-- The first localization kernel of the complex dual centre. -/
abbrev DualCentreSha (hG : IsConnectedReductive G) :=
  ↥(absoluteSha (PlaceEmbeddings.standard F) (dualCentreRep hG) 1)

omit [NumberField F] in
private theorem res_zero {P : Type} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
    (φ : P →ₜ* Γ) {A B : Rep.{0} ℤ Γ} [IsSmoothRep A] [IsSmoothRep B]
    (f : A ⟶ B) (x : cohomology A 1)
    (hx : ProfiniteCohomology.map φ (𝟙 (Rep.res (φ : P →* Γ) A)) 1 x = 0) :
    ProfiniteCohomology.map φ (𝟙 (Rep.res (φ : P →* Γ) B)) 1 (coeffMap f 1 x) = 0 := by
  rw [map_coeffMap, Category.comp_id, ← Category.id_comp ((Rep.resFunctor (φ : P →* Γ)).map f),
    ← cohomologyMap_map, hx, map_zero]

/-- The map on Hasse kernels uses the induced map on continuous cohomology. -/
def dualCentreShaMap (hG : IsConnectedReductive G) (hH : IsConnectedReductive H) (f : G ⟶ H) :
    DualCentreSha hH →+ DualCentreSha hG :=
  let c := dualCentreMap hG hH f
  ((coeffMap c 1).hom.toAddMonoidHom.comp
    (absoluteSha (PlaceEmbeddings.standard F) (dualCentreRep hH) 1).subtype).codRestrict _ (by
      intro x
      obtain ⟨hfin, hinf⟩ := (mem_absoluteSha _ _).mp x.property
      apply (mem_absoluteSha _ _).mpr
      exact ⟨fun v => res_zero (decompositionHom _ ((PlaceEmbeddings.standard F).finite v))
        c x.val (hfin v), fun v hv => res_zero
          (decompositionHom _ ((PlaceEmbeddings.standard F).infinite v)) c x.val (hinf v hv)⟩)

end Langlands.Stabilization.Singular
