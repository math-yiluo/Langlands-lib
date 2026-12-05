import Langlands.AbelianScheme.RegularModel.NumericalDataStatement
import Langlands.AbelianScheme.RegularModel.PointedRegularFibre
import Langlands.AbelianScheme.RegularModel.RegularProperModelGeometry
import Langlands.AlgebraicGeometry.CurveConstantField
import Langlands.AlgebraicGeometry.DvrAffineReducedFibre.SchemeNormalizationAffine
import Langlands.AlgebraicGeometry.Picard.PrimeDivisorEquations
import Langlands.AlgebraicGeometry.ReducedSubscheme
import StacksFrontier.AlgebraicGeometry.Morphisms.Fibres.GenericPointCoheight
import WeilConjectures.AlgebraicGeometry.GlobalSectionsProper

/-! # Reduced components of the closed fibre of a regular model -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
  AlgebraicGeometry TopologicalSpace IsLocalRing
open scoped AlgebraicGeometry.Scheme.Modules

namespace Langlands.AbelianScheme

section Components

variable {R : Type u} [CommRing R] [IsLocalRing R] {X : Scheme.{u}}
  (x : X ⟶ Spec (.of R)) (s : ModelComponentIndex x)

local notation "Y" => modelClosedFibre x
local notation "C" => modelComponent x s
local notation "p" => modelComponentHom x s
local notation "k₀" => IsLocalRing.ResidueField R

/-- The reduced induced subscheme of a closed-fibre component is integral. -/
theorem isIntegral_modelComponent : IsIntegral C := by
  let Z : Closeds Y := ⟨s.1, isClosed_of_mem_irreducibleComponents s.1 s.2⟩
  let j := (modelComponentIdeal x s).subschemeι
  have hrange : Set.range j = s.1 :=
    Langlands.AlgebraicGeometry.ReducedSubscheme.range_subschemeι_vanishingIdeal Z
  let : IsReduced C := Langlands.AlgebraicGeometry.ReducedSubscheme.isReduced_vanishingIdeal_subscheme Z
  let : IrreducibleSpace C := j.isEmbedding.toHomeomorph.irreducibleSpace_iff.mpr
    (Subtype.irreducibleSpace (hrange.symm ▸ s.2.1))
  exact isIntegral_of_irreducibleSpace_of_isReduced C

/-- The quotient residue-field fibre is a closed subscheme of the model. -/
theorem isClosedImmersion_modelClosedFibreι : IsClosedImmersion (modelClosedFibreι x) := by
  let : IsClosedImmersion (Spec.algebraMap R k₀) := by
    change IsClosedImmersion (Spec.map (CommRingCat.ofHom (algebraMap R k₀)))
    exact IsClosedImmersion.spec_of_surjective _ IsLocalRing.residue_surjective
  infer_instance

/-- The image of a reduced component in the model is its component set in
the image of the closed fibre. -/
theorem range_modelComponentι : Set.range (modelComponentι x s) = modelClosedFibreι x '' s.1 := by
  let Z : Closeds Y := ⟨s.1, isClosed_of_mem_irreducibleComponents s.1 s.2⟩
  let j := (modelComponentIdeal x s).subschemeι
  have hrange : Set.range j = s.1 :=
    Langlands.AlgebraicGeometry.ReducedSubscheme.range_subschemeι_vanishingIdeal Z
  change Set.range (j ≫ modelClosedFibreι x) = _
  rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp, hrange]

/-- The residue-field structure of a component and its inclusion into the
model are compatible with the map to the base spectrum. -/
theorem modelComponentHom_comp_residue :
    p ≫ Spec.algebraMap R k₀ = modelComponentι x s ≫ x := by
  simp only [modelComponentHom, modelComponentι, modelClosedFibreHom, modelClosedFibreι,
    Category.assoc, pullback.condition]

open Langlands.AlgebraicGeometry.Picard.PrimeDivisor in
/-- The ideal of a component in the total model is the reduced ideal of the
closure of its generic point. -/
theorem ker_modelComponentι_eq_closureIdeal :
    (modelComponentι x s).ker = closureIdeal (modelClosedFibreι x s.2.1.genericPoint) := by
  let η := s.2.1.genericPoint
  let ι := modelClosedFibreι x
  let Z : Closeds Y := ⟨s.1, isClosed_of_mem_irreducibleComponents s.1 s.2⟩
  let : IsClosedImmersion ι := isClosedImmersion_modelClosedFibreι x
  let : IsIntegral C := isIntegral_modelComponent x s
  have hη : IsGenericPoint η s.1 := s.2.1.isGenericPoint_genericPoint Z.2
  have hr : Set.range (modelComponentι x s) = closure ({ι η} : Set X) := by
    rw [range_modelComponentι, ← hη.def,
      ← ι.isClosedEmbedding.closure_image_eq, Set.image_singleton]
  have hv := Scheme.IdealSheafData.map_vanishingIdeal (modelComponentι x s) (⊤ : Closeds C)
  simp only [Scheme.IdealSheafData.vanishingIdeal_top, Scheme.nilradical_eq_bot,
    Scheme.IdealSheafData.map_bot, Closeds.coe_top, Set.image_univ, hr] at hv
  have hclosure : Closeds.closure (closure ({ι η} : Set X)) =
      ⟨closure ({ι η} : Set X), isClosed_closure⟩ :=
    SetLike.coe_injective (IsClosed.closure_eq isClosed_closure)
  rw [hclosure] at hv
  exact hv

/-- A proper reduced component has a finite extension of the residue field as
its constant field. -/
theorem isField_modelComponent_globalSections [IsProper x] : IsField Γ(C, ⊤) := by
  let : IsIntegral C := isIntegral_modelComponent x s
  let : (C).Over (Spec (.of k₀)) := ⟨p⟩
  let : IsProper (C ↘ Spec (.of k₀)) := inferInstanceAs (IsProper p)
  exact Scheme.isField_globalSections_of_universallyClosed (k := k₀) (X := C)

/-- The degree of the constant field of a proper reduced component is positive. -/
theorem modelComponentConstantDegree_pos [IsProper x] : 0 < modelComponentConstantDegree x s := by
  let : (C).Over (Spec (.of k₀)) := ⟨p⟩
  let : IsProper (C ↘ Spec (.of k₀)) := inferInstanceAs (IsProper p)
  let : Nontrivial Γ(C, ⊤) := (isField_modelComponent_globalSections x s).nontrivial
  let : Algebra k₀ Γ(C, ⊤) := (p).ΓAlgebra
  let : Module.Finite k₀ Γ(C, ⊤) := Scheme.finite_globalSectionsRingHom_of_isProper
  change 0 < Module.finrank k₀ Γ(C, ⊤)
  exact Module.finrank_pos

open Langlands.AlgebraicGeometry in
/-- Over the constant field of a reduced component, its first cohomology
dimension is the genus over the residue field divided by the constant degree. -/
theorem exists_mul_modelComponentConstantDegree [IsProper x] :
    ∃ g : ℕ, g * modelComponentConstantDegree x s = modelComponentH1Dimension x s := by
  let κ := Γ(C, ⊤)
  let : Field κ := (isField_modelComponent_globalSections x s).toField
  let : Algebra k₀ κ := (p).ΓAlgebra
  let : (C).Over (Spec (.of k₀)) := ⟨p⟩
  let : (C).Over (Spec (.of κ)) := ⟨(C).toSpecΓ⟩
  have hκ : (C ↘ Spec (.of κ)) ≫ Spec.algebraMap k₀ κ = C ↘ Spec (.of k₀) :=
    Scheme.toSpecΓ_steinFactorizationBase p
  let O : (C).Modules := 𝟙_ (C).Modules
  refine ⟨Scheme.arithmeticGenus κ C, ?_⟩
  change O.finrankH κ 1 * Module.finrank k₀ κ = O.finrankH k₀ 1
  exact (mul_comm _ _).trans (finrankH_eq_finrank_mul hκ O 1).symm

open Langlands.AlgebraicGeometry in
/-- The residue-field degree of every sheaf of modules on a reduced proper
component is divisible by the component's constant-field degree. -/
theorem modelComponentConstantDegree_dvd_degree [IsProper x] (M : (C).Modules) :
    let : (C).Over (Spec (.of k₀)) := ⟨p⟩
    (modelComponentConstantDegree x s : ℤ) ∣ M.degree k₀ := by
  let κ := Γ(C, ⊤)
  let : Field κ := (isField_modelComponent_globalSections x s).toField
  let : Algebra k₀ κ := (p).ΓAlgebra
  let : (C).Over (Spec (.of k₀)) := ⟨p⟩
  let : (C).Over (Spec (.of κ)) := ⟨(C).toSpecΓ⟩
  have hκ : (C ↘ Spec (.of κ)) ≫ Spec.algebraMap k₀ κ = C ↘ Spec (.of k₀) :=
    Scheme.toSpecΓ_steinFactorizationBase p
  change (Module.finrank k₀ κ : ℤ) ∣ M.degree k₀
  refine ⟨M.degree κ, ?_⟩
  let O : (C).Modules := 𝟙_ (C).Modules
  change M.eulerChar k₀ - O.eulerChar k₀ =
    (Module.finrank k₀ κ : ℤ) * (M.eulerChar κ - O.eulerChar κ)
  rw [eulerChar_eq_finrank_mul hκ M, eulerChar_eq_finrank_mul hκ O, mul_sub]

end Components

open Langlands.AlgebraicGeometry.DvrAffineReducedFibre in
/-- The generic point of a reduced component of the closed fibre has
coheight one in the total space. -/
theorem coheight_modelComponentGenericPoint
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] {X : Scheme.{u}}
    (x : X ⟶ Spec (.of R)) [Flat x] [LocallyOfFiniteType x] (s : ModelComponentIndex x) :
    Order.coheight (modelClosedFibreι x s.2.1.genericPoint) = 1 := by
  let η := s.2.1.genericPoint
  let e := modelClosedFibreIsoFibre x
  have hη : η ∈ genericPoints (modelClosedFibre x) := by
    change closure ({η} : Set (modelClosedFibre x)) ∈ irreducibleComponents (modelClosedFibre x)
    rw [(s.2.1.isGenericPoint_genericPoint (isClosed_of_mem_irreducibleComponents s.1 s.2)).def]
    exact s.2
  have hy : e.hom η ∈ genericPoints (x.fiber (closedPoint R)) :=
    mem_genericPoints_of_homeomorph (Scheme.homeoOfIso e) hη
  have hco := coheight_fiberι_eq_one_of_isDedekindDomain (A := R) x
    (IsDiscreteValuationRing.not_a_field R) hy
  change Order.coheight ((e.hom ≫ x.fiberι (closedPoint R)) η) = 1 at hco
  rwa [modelClosedFibreIsoFibre_hom_ι] at hco

open Langlands.AlgebraicGeometry.Picard.PrimeDivisor in
/-- Every reduced special-fibre component of a regular proper model is an
effective Cartier divisor in the total space. -/
theorem isInvertible_modelComponent_ker
    {R K : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    {C X : Scheme.{u}} (c : C ⟶ Spec (.of K)) (x : X ⟶ Spec (.of R)) (i : C ⟶ X)
    (hc : IsSmoothProperCurve c) (hmodel : IsRegularProperModel c x i)
    (s : ModelComponentIndex x) :
    (modelComponentι x s).ker.IsInvertible := by
  let : IsRegular X := hmodel.1
  let : IsProper x := hmodel.2.1
  let : Flat x := hmodel.2.2.1
  let : IsIntegral X := regularProperModel_isIntegral c x i hc hmodel
  let : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian x
  rw [ker_modelComponentι_eq_closureIdeal]
  intro y
  obtain ⟨U, hU, a, ha, heq⟩ := exists_affine_equation _
    (coheight_modelComponentGenericPoint x s)
    (IsRegular.uniqueFactorizationMonoid_stalk (X := X)) y
  let : Nonempty U.1 := ⟨⟨y, hU⟩⟩
  exact ⟨U, hU, a, mem_nonZeroDivisors_of_ne_zero ha, heq⟩

/-- Every reduced special-fibre component is one-dimensional. -/
theorem topologicalKrullDim_modelComponent
    {R K : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    {C X : Scheme.{u}} (c : C ⟶ Spec (.of K)) (x : X ⟶ Spec (.of R)) (i : C ⟶ X)
    (hc : IsSmoothProperCurve c) (hmodel : IsRegularProperModel c x i)
    (s : ModelComponentIndex x) : topologicalKrullDim (modelComponent x s) = 1 := by
  let Y := modelClosedFibre x
  let e := Scheme.homeoOfIso (modelClosedFibreIsoFibre x)
  let Z : Closeds Y := ⟨s.1, isClosed_of_mem_irreducibleComponents s.1 s.2⟩
  let j := (modelComponentIdeal x s).subschemeι
  have hj : Set.range j = s.1 := Langlands.AlgebraicGeometry.ReducedSubscheme.range_subschemeι_vanishingIdeal Z
  have he : e '' s.1 ∈ irreducibleComponents (x.fiber (closedPoint R)) := by
    rw [← e.preimage_symm]
    obtain ⟨y, hy⟩ := s.2.1.nonempty
    exact preimage_mem_irreducibleComponents s.2 e.symm.isOpenEmbedding
      ⟨y, hy, ⟨e y, e.symm_apply_apply y⟩⟩
  let e' := j.isEmbedding.toHomeomorph.trans
    ((Homeomorph.setCongr hj).trans (e.isEmbedding.homeomorphImage s.1))
  exact (IsHomeomorph.topologicalKrullDim_eq _ e'.isHomeomorph).trans
    (regularProperModel_fibre_component_dim c x i hc hmodel (closedPoint R) (e '' s.1) he)

end Langlands.AbelianScheme
