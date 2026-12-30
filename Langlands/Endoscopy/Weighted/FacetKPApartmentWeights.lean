import Langlands.Endoscopy.Weighted.FacetGeometricWeights
import Langlands.Endoscopy.Weighted.FacetKPGraded
import Langlands.Endoscopy.Weighted.FacetProjectionProof
import Langlands.Geometry.Building.KPMoyPrasadGradedLieCoordinates
import Langlands.Geometry.Building.KPParahoricContractionProof
import Langlands.Geometry.Building.MoyPrasadInstability.IntegralCocharacter
import Langlands.Geometry.Building.MoyPrasadInstability.WeightSupport
import Langlands.GroupScheme.Lie.ElementCentralizer

/-! # Cocharacter projections of chart and apartment lattices -/

noncomputable section
universe i x y r u

open CategoryTheory AlgebraicGeometry
open scoped ValuativeRel CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.Geometry.Building

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 160000

namespace Langlands.GroupScheme.Lie.FiniteCoordinates

variable {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] {N : ℕ} (c : FiniteCoordinates G N)
  (ν : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G)

theorem weightPart_of_mem_powerWeight {m : ℤ} {X : Additive (lieKernel G F)}
    (hX : X ∈ weightSpace ν (Gm.powerHom (Spec (CommRingCat.of F)) m)) (n : ℤ) :
    c.weightPart F ν n X = if n = m then X else 0 := by
  have hid : lieKernelMapLinear G (Algebra.ofId F F) X = X := by
    apply Additive.toMul.injective
    rw [lieKernelMapLinear_toMul, show Algebra.ofId F F = AlgHom.id F F by ext, lieKernelMap_id]
  simpa only [hid] using c.weightPart_lieKernelMapLinear F ν hX n

variable [LocallyOfFiniteType G.X.hom]

/-- A matrix weight projector computes the corresponding Laurent coefficient
of the universal adjoint action of the cocharacter. -/
theorem weightPart_eq_weightCoeffs (n : ℤ) (X : Additive (lieKernel G F)) :
    c.weightPart F ν n X = DynamicRingLie.weightCoeffs F G ν X (fun _ => n) := by
  have hX : X ∈ ⨆ m : ℤ, weightSpace ν (Gm.powerHom (Spec (CommRingCat.of F)) m) := by
    rw [Lie.iSup_weightSpace_powerHom_eq_top]
    exact Submodule.mem_top
  refine Submodule.iSup_induction _ (motive := fun Z => c.weightPart F ν n Z =
    DynamicRingLie.weightCoeffs F G ν Z (fun _ => n)) hX ?_ ?_ ?_
  · intro m Z hZ
    rw [c.weightPart_of_mem_powerWeight ν hZ,
      DynamicRingLie.weightCoeffs_apply_of_mem F G ν Z m n hZ]
  · simp [DynamicRingLie.weightCoeffs]
  · intro A B hA hB
    rw [map_add, hA, hB]
    simp only [DynamicRingLie.weightCoeffs, map_add, Finsupp.add_apply]

/-- Transport of a weight projector by a rational inner automorphism. -/
theorem weightPart_adjoint_innerIso (d : rationalPoints G) (n : ℤ)
    (X : Additive (lieKernel G F)) :
    c.weightPart F (ν ≫ (G.innerIso d).hom) n
        (GroupScheme.adjoint G F (AffineWeil.sectionsCoeffEquiv F G d) X) =
      GroupScheme.adjoint G F (AffineWeil.sectionsCoeffEquiv F G d) (c.weightPart F ν n X) := by
  let f := (G.innerIso d).hom
  have hd (Z : Additive (lieKernel G F)) :
      Lie.targetMapLinear f F Z =
        GroupScheme.adjoint G F (AffineWeil.sectionsCoeffEquiv F G d) Z := by
    rw [show f = (G.innerIso d).hom from rfl, Lie.targetMapLinear_innerIso,
      constantPoint_eq_sectionsCoeffEquiv]
  rw [← hd X, ← hd (c.weightPart F ν n X)]
  have hX : X ∈ ⨆ m : ℤ, weightSpace ν (Gm.powerHom (Spec (CommRingCat.of F)) m) := by
    rw [Lie.iSup_weightSpace_powerHom_eq_top]
    exact Submodule.mem_top
  refine Submodule.iSup_induction _ (motive := fun Z =>
    c.weightPart F (ν ≫ f) n (Lie.targetMapLinear f F Z) =
      Lie.targetMapLinear f F (c.weightPart F ν n Z)) hX ?_ ?_ ?_
  · intro m Z hZ
    rw [c.weightPart_of_mem_powerWeight _ (lieKernelHomLinear_mem_weightSpace f ν _ hZ),
      c.weightPart_of_mem_powerWeight ν hZ]
    split <;> simp
  · simp
  · intro A B hA hB
    rw [map_add, map_add, hA, hB, map_add, map_add]

end Langlands.GroupScheme.Lie.FiniteCoordinates

namespace Langlands.Endoscopy.Weighted.Facet

open Nonstandard
open scoped RationalLie GroupScheme.Lie.FieldLie

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

section KP

open ParahoricBuildingData.LieFiltrationData

variable {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  (Bd : KPBuildingDatum G) (hP : Bd.base.SatisfiesApartmentAxioms)
  (ν : cocharacterLattice Bd.base.S) {N : ℕ} (c : Lie.FiniteCoordinates G N)

local notation "λν" => CommGroupScheme.groupHom ν ≫ Bd.base.i
local notation "eG" => GenericLie.equiv 𝒪[F] G

private theorem kpLieFiltration_weightPart_nonneg (x : Bd.base.Apartment) (t : NNReal)
    (n : ℤ) {X : RationalLie.Space G}
    (hX : (eG).symm X ∈ (kpLieFiltration Bd hP).lieFiltration x t) :
    (eG).symm (c.weightPart F (λν) n X) ∈ (kpLieFiltration Bd hP).lieFiltration x t := by
  rw [← (kpLieFiltration Bd hP).lieFiltrationReal_coe] at hX ⊢
  let h := minimalCongruentCentralizerOrder F G Bd.base
  let M := Bd.base.moyPrasadModel moyPrasadModel hP h x 0
  let N' := Bd.base.moyPrasadModel moyPrasadModel hP h x t
  let a := Bd.base.moyPrasadModelAction moyPrasadModel hP h x t
  let f := Bd.base.moyPrasadLieFiltrationEquiv moyPrasadModel
    Langlands.Geometry.Building.centralizerModel affineRootGroupModel minimalCongruentOrder hP h x t
  let _ : Smooth G.X.hom := Bd.base.isConnectedReductive.smooth
  let _ : Smooth N'.group.X.hom := Bd.base.moyPrasadModel_isSmooth moyPrasadModel hP h x t
  obtain ⟨χ, hχ⟩ := Bd.base.exists_moyPrasadModelCocharacter moyPrasadModel hP h x ν
  let Y : N'.LieModule := f.symm ⟨(eG).symm X, hX⟩
  have hY : (eG) (N'.lieMap Y) = X := by
    change (eG) (f Y).val = X
    simp only [Y, LinearEquiv.apply_symm_apply]
  have hw := IntegralModel.weightCoeffs_lieMap M N' a
    (Bd.base.moyPrasadModelAction_genericPoints moyPrasadModel hP h x t) χ Y
  rw [hχ, hY] at hw
  rw [c.weightPart_eq_weightCoeffs, hw, Finsupp.mapRange_apply, LinearEquiv.symm_apply_apply]
  exact (f (a.cocharacterCoefficients χ Y (fun _ => n))).property

/-- Each weight component for a cocharacter in the apartment torus stays
inside every Moy–Prasad lattice in this apartment. -/
theorem kpLieFiltration_weightPart (x : Bd.base.Apartment) (t : ℝ)
    (n : ℤ) {X : RationalLie.Space G}
    (hX : (eG).symm X ∈ (kpLieFiltration Bd hP).lieFiltrationReal x t) :
    (eG).symm (c.weightPart F (λν) n X) ∈ (kpLieFiltration Bd hP).lieFiltrationReal x t := by
  rw [mem_lieFiltrationReal] at hX ⊢
  intro a ha
  have h := hX a ha
  rw [GenericLie.smul_def, ← map_smul] at h
  rw [GenericLie.smul_def, ← map_smul, ← map_smul]
  exact kpLieFiltration_weightPart_nonneg Bd hP ν c x (shiftedIndex t) n h

end KP

namespace Chart

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
  {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
  {C : Chart R P} {ν : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ C.G}
  {w : D.X →ₗ[ℤ] ℤ}

local notation "extLie" => lieKernelMapLinear C.G (Algebra.ofId F (SeparableClosure F))

/-- Projection in split toral and root coordinates for the integer weights
given by `w`. All toral vectors have weight zero. -/
def splitWeightPart {K : Type*} [Field K] (w : D.X →ₗ[ℤ] ℤ) (n : ℤ)
    (Y : ToralPoint D K × (R → K)) : ToralPoint D K × (R → K) :=
  (if n = 0 then Y.1 else 0, fun a : R => if w (D.datum.root a) = n then Y.2 a else 0)

theorem InApartment.expand_weightPart (h : C.InApartment ν w)
    {N : ℕ} (c : Lie.FiniteCoordinates C.G N) (n : ℤ) (X : RationalLie.Space C.G) :
    C.expand.symm (extLie (c.weightPart F ν n X)) =
      splitWeightPart w n (C.expand.symm (extLie X)) := by
  have hX : X ∈ ⨆ m : ℤ, weightSpace ν (Gm.powerHom (Spec (CommRingCat.of F)) m) := by
    rw [Lie.iSup_weightSpace_powerHom_eq_top]
    exact Submodule.mem_top
  refine Submodule.iSup_induction _ (motive := fun Z =>
    C.expand.symm (extLie (c.weightPart F ν n Z)) =
      splitWeightPart w n (C.expand.symm (extLie Z)))
    hX ?_ ?_ ?_
  · intro m Z hZ
    obtain ⟨ht, hr⟩ := h.weight_support hZ
    unfold splitWeightPart
    rw [c.weightPart_of_mem_powerWeight ν hZ]
    refine Prod.ext ?_ (funext fun a => ?_)
    · by_cases hnm : n = m
      · subst n
        by_cases hm : m = 0
        · simp [hm]
        · simp [hm, ht hm]
      · by_cases hn : n = 0
        · have hm : m ≠ 0 := fun he => hnm (hn.trans he.symm)
          simp [hnm, ht hm]
        · simp [hnm, hn]
    · by_cases hnm : n = m
      · subst n
        by_cases he : w (D.datum.root a) = m
        · simp [he]
        · simp [he, hr a he]
      · by_cases he : w (D.datum.root a) = n
        · have hm := hr a (fun e => hnm (he.symm.trans e))
          simp [hnm, hm, he]
        · simp [hnm, he]
  · simp [splitWeightPart]
    rfl
  · intro U V hU hV
    simp only [map_add, hU, hV]
    unfold splitWeightPart
    refine Prod.ext ?_ (funext fun a => ?_)
    · by_cases hn : n = 0 <;> simp [hn]
    · by_cases he : w (D.datum.root a) = n <;> simp [he]

/-- The weight projection of an apartment cocharacter preserves the rational
split bound at every depth, including at nonregular positions. -/
theorem InApartment.splitBound_weightPart (h : C.InApartment ν w)
    {N : ℕ} (c : Lie.FiniteCoordinates C.G N) (n : ℤ) {v : ToralPoint D ℚ} {t : ℚ}
    {X : RationalLie.Space C.G} (hX : C.splitBound v t (extLie X)) :
    C.splitBound v t (extLie (c.weightPart F ν n X)) := by
  constructor
  · intro χ
    rw [h.expand_weightPart c]
    by_cases hn : n = 0
    · simpa only [splitWeightPart, ite_eq_left hn] using hX.1 χ
    · simp [splitWeightPart, hn]
  · intro a
    rw [h.expand_weightPart c]
    by_cases he : w (D.datum.root a) = n
    · simpa only [splitWeightPart, ite_eq_left he] using hX.2 a
    · simp [splitWeightPart, he]

end Chart
end Langlands.Endoscopy.Weighted.Facet
