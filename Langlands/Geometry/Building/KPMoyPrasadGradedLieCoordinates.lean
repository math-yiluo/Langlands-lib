import Langlands.Geometry.Building.KPMoyPrasadSpecialFibreActions
import Langlands.Geometry.Building.KPMoyPrasadLieSpanProof
import Langlands.Geometry.Building.KPLieGradedResidue

/-! # Coordinates on the nonnegative Moy–Prasad Lie grades -/

noncomputable section

universe u v

open CategoryTheory AlgebraicGeometry
open scoped Matrix NNReal ValuativeRel
open Langlands.GroupScheme

namespace Langlands.GroupScheme.IntegralModel

variable {R K : Type u} [CommRing R] [IsDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K] [IsLocalRing R]
  {G : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom G.X.hom]

local notation "k" => IsLocalRing.ResidueField R
local notation "k₀" => CommAlgCat.of (CommRingCat.of k) k

/-- Reduction of an integral tangent vector in given coordinates on the special fibre. -/
def lieCoordinateReduction (M : IntegralModel R K G) {d : ℕ}
    (c : Lie.FiniteCoordinates M.specialFibre d) : M.LieModule →ₗ[R] (Fin d → k) :=
  (((GenericLie.equiv R M.specialFibre).trans (c.equiv k₀)).toLinearMap.restrictScalars R).comp
    M.lieReduction

private theorem lieCoordinateReduction_surjective {M : IntegralModel R K G} (hM : M.IsSmooth)
    {d : ℕ} (c : Lie.FiniteCoordinates M.specialFibre d) :
    Function.Surjective (M.lieCoordinateReduction c) :=
  ((c.equiv k₀).surjective.comp (GenericLie.equiv R M.specialFibre).surjective).comp
    (lieReduction_surjective hM)

private theorem ker_lieCoordinateReduction {M : IntegralModel R K G} (hM : M.IsSmooth)
    {d : ℕ} (c : Lie.FiniteCoordinates M.specialFibre d) :
    LinearMap.ker (M.lieCoordinateReduction c) =
      IsLocalRing.maximalIdeal R • (⊤ : Submodule R M.LieModule) := by
  rw [← ker_lieReduction hM]
  ext X
  simp only [LinearMap.mem_ker, lieCoordinateReduction, LinearMap.comp_apply,
    LinearMap.restrictScalars_apply, LinearEquiv.coe_coe, LinearEquiv.map_eq_zero_iff]

private theorem range_lieCoordinateReduction_comp
    {M N : IntegralModel R K G} (hN : N.IsSmooth) (φ : N.Hom M (𝟙 G))
    {d e : ℕ} (c : Lie.FiniteCoordinates M.specialFibre d)
    (cN : Lie.FiniteCoordinates N.specialFibre e) :
    (LinearMap.range (Lie.targetMapLinear φ.hom (CommRingCat.of R))).map
        (M.lieCoordinateReduction c) =
      (LinearMap.range ((cN.targetMatrix c φ.specialFibreMap k₀).mulVecLin)).restrictScalars R := by
  rw [← LinearMap.range_comp, ← LinearMap.range_restrictScalars]
  have h : (M.lieCoordinateReduction c).comp (Lie.targetMapLinear φ.hom (CommRingCat.of R)) =
      (((cN.targetMatrix c φ.specialFibreMap k₀).mulVecLin).restrictScalars R).comp
        (N.lieCoordinateReduction cN) := by
    apply LinearMap.ext
    intro X
    simp only [lieCoordinateReduction, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
      LinearEquiv.coe_coe, LinearEquiv.trans_apply, φ.lieReduction_naturality, GenericLie.map_apply,
      LinearEquiv.apply_symm_apply, Matrix.mulVecLin_apply]
    exact (Lie.FiniteCoordinates.targetMatrix_mulVec cN c φ.specialFibreMap k₀
      (GenericLie.equiv R N.specialFibre (N.lieReduction X))).symm
  rw [h, LinearMap.range_comp_of_range_eq_top _
    (LinearMap.range_eq_top.mpr (lieCoordinateReduction_surjective hN cN))]

set_option maxHeartbeats 450000 in
/-- If the strict lattice is the sum of the Lie lattices of a family of integral depth
inclusions and contains the maximal ideal times the non-strict lattice, projection from
the special-fibre tangent space gives coordinates on the integral Lie quotient. -/
theorem lieQuotientCoordinates {M : IntegralModel R K G} (hM : M.IsSmooth)
    {d : ℕ} (c : Lie.FiniteCoordinates M.specialFibre d)
    {ι : Type v} (N : ι → IntegralModel R K G) (hN : ∀ i, (N i).IsSmooth)
    (φ : ∀ i, (N i).Hom M (𝟙 G))
    (dN : ι → ℕ) (cN : ∀ i, Lie.FiniteCoordinates (N i).specialFibre (dN i))
    {A W : Submodule R (GenericLie R G)}
    (eA : M.LieModule ≃ₗ[R] A) (heA : ∀ X, (eA X).1 = M.lieMap X)
    (hW : W = ⨆ i, (N i).lieLattice) (hAW : IsLocalRing.maximalIdeal R • A ≤ W)
    {H : GroupScheme (Spec (CommRingCat.of k))} {ρ : MatrixRepresentation H (Fin d)}
    (q : MatrixRepresentation.QuotientRepresentation ρ
      (⨆ i, LinearMap.range (((cN i).targetMatrix c (φ i).specialFibreMap k₀).mulVecLin))) :
    ∃ e : (A ⧸ W.comap A.subtype) ≃ₗ[R] (Fin q.dimension → k),
      ∀ X, e (Submodule.Quotient.mk (eA X)) = q.projection *ᵥ M.lieCoordinateReduction c X := by
  let red := M.lieCoordinateReduction c
  let p := q.projection.mulVecLin.restrictScalars R
  let δ := fun i => Lie.targetMapLinear (φ i).hom (CommRingCat.of R)
  let B := ⨆ i, LinearMap.range (δ i)
  have hBmap : B.map M.lieMap = W := by
    rw [hW, Submodule.map_iSup]
    congr 1
    funext i
    rw [← LinearMap.range_comp]
    have hcomp : M.lieMap.comp (δ i) = (N i).lieMap := by
      ext X
      exact ((φ i).lieMap_naturality X).trans (GenericLie.map_id R _)
    rw [hcomp]
    rfl
  have hB : B = W.comap M.lieMap := by
    rw [← hBmap, Submodule.comap_map_eq_of_injective M.lieMap_injective]
  have hkernel : LinearMap.ker red ≤ B := by
    rw [ker_lieCoordinateReduction hM, hB, ← Submodule.map_le_iff_le_comap,
      Submodule.map_smul'', Submodule.map_top]
    have hAmap : M.lieMap = A.subtype.comp eA.toLinearMap := by
      ext X
      exact (heA X).symm
    rw [hAmap, LinearEquiv.range_comp, Submodule.range_subtype]
    exact hAW
  have hred : B.map red = LinearMap.ker p := by
    rw [LinearMap.ker_restrictScalars, q.ker_projection, Submodule.restrictScalars_iSup,
      Submodule.map_iSup]
    congr 1
    funext i
    exact range_lieCoordinateReduction_comp (hN i) (φ i) c (cN i)
  let f := (p.comp red).comp eA.symm.toLinearMap
  have hf : LinearMap.ker f = W.comap A.subtype := by
    rw [LinearMap.ker_comp, LinearMap.ker_comp, ← hred, Submodule.comap_map_eq_self hkernel, hB]
    ext X
    change M.lieMap (eA.symm X) ∈ W ↔ X.1 ∈ W
    rw [← heA, eA.apply_symm_apply]
  have hsurj : Function.Surjective f :=
    (q.projection_surjective.comp (lieCoordinateReduction_surjective hM c)).comp eA.symm.surjective
  refine ⟨(Submodule.quotEquivOfEq _ _ hf.symm).trans (f.quotKerEquivOfSurjective hsurj), ?_⟩
  intro X
  rw [LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk, LinearMap.quotKerEquivOfSurjective_apply_mk]
  change p (red (eA.symm (eA X))) = _
  rw [eA.symm_apply_apply]
  rfl

end Langlands.GroupScheme.IntegralModel

namespace Langlands.Geometry.Building.ParahoricBuildingData

open LieFiltrationData

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  (P : ParahoricBuildingData G) (hG : MoyPrasadModelStatement.{u})
  (hZ : CentralizerModelStatement.{u}) (hU : AffineRootGroupModelStatement.{u})
  (hOrder : MinimalCongruentOrderStatement.{u}) (hP : P.SatisfiesApartmentAxioms)
  (h : P.MinimalCongruentCentralizerOrder) (x : P.Apartment)

set_option quotPrecheck false in
local notation "R₀" => ↥𝒪[F]
set_option quotPrecheck false in
local notation "k" => 𝓀[F]
local notation "𝒢" => P.moyPrasadModel hG hP h x
local notation "L" => P.lieFiltrationData hZ hU hOrder hP
local notation "c" => P.moyPrasadSpecialFibreLieCoordinates hG hP h x
local notation "q" => P.moyPrasadSpecialFibreGradedQuotient hG hP h x

private theorem lieFiltrationPlusReal_coe_eq_iSup (L' : P.LieFiltrationData) (r : ℝ≥0) :
    L'.lieFiltrationPlusReal x (r : ℝ) =
      ⨆ s : {s : ℝ≥0 // r < s}, L'.lieFiltration x s.1 := by
  refine le_antisymm (iSup₂_le fun t ht => ?_) (iSup_le fun s => ?_)
  · let t' : ℝ≥0 := ⟨t, r.coe_nonneg.trans ht.le⟩
    exact (le_of_eq (L'.lieFiltrationReal_coe x t')).trans
      (le_iSup (fun s : {s : ℝ≥0 // r < s} => L'.lieFiltration x s.1)
        ⟨t', NNReal.coe_lt_coe.mp ht⟩)
  · rw [← L'.lieFiltrationReal_coe]
    exact L'.lieFiltrationReal_le_lieFiltrationPlusReal x (NNReal.coe_lt_coe.mpr s.2)

private theorem lieFiltrationReal_eq_modelLieLattice (r : ℝ≥0) :
    (L).lieFiltrationReal x (r : ℝ) = (𝒢 r).lieLattice :=
  ((L).lieFiltrationReal_coe x r).trans (moyPrasadLieSpan F G P hG hZ hU hOrder hP h x r).symm

/-- Convert an integral tangent vector into the representative in the constructed
non-strict Lie filtration at a nonnegative depth. -/
def moyPrasadLieFiltrationEquiv (r : ℝ≥0) :
    (𝒢 r).LieModule ≃ₗ[R₀] (L).lieFiltrationReal x (r : ℝ) :=
  (𝒢 r).lieLatticeEquiv.trans (LinearEquiv.ofEq _ _
    (lieFiltrationReal_eq_modelLieLattice P hG hZ hU hOrder hP h x r).symm)

theorem moyPrasadLieFiltrationEquiv_val (r : ℝ≥0) (X : (𝒢 r).LieModule) :
    (P.moyPrasadLieFiltrationEquiv hG hZ hU hOrder hP h x r X).1 = (𝒢 r).lieMap X := rfl

set_option maxHeartbeats 450000 in
/-- The special-fibre graded quotient coordinates compute the residue-field coordinates of
the constructed Lie grade at nonnegative depths. -/
theorem moyPrasadGradedLieCoordinates (hL : (L).IsPeriodic) (r : ℝ≥0) :
    letI := (L).gradedLieResidueModule hL x (r : ℝ)
    ∃ e : (L).gradedLie x (r : ℝ) ≃ₗ[k] (Fin (q r).dimension → k),
      ∀ X : (𝒢 r).LieModule,
        e (Submodule.Quotient.mk (P.moyPrasadLieFiltrationEquiv hG hZ hU hOrder hP h x r X)) =
          (q r).projection *ᵥ (𝒢 r).lieCoordinateReduction (c r) X := by
  let _ := (L).gradedLieResidueModule hL x (r : ℝ)
  have := (L).gradedLieResidue_isScalarTower hL x (r : ℝ)
  have hW : (L).lieFiltrationPlusReal x (r : ℝ) =
      ⨆ s : {s : ℝ≥0 // r < s}, (𝒢 s.1).lieLattice :=
    (lieFiltrationPlusReal_coe_eq_iSup P x L r).trans
      (congrArg iSup (funext fun s => (moyPrasadLieSpan F G P hG hZ hU hOrder hP h x s.1).symm))
  have hAW : 𝓂[F] • (L).lieFiltrationReal x (r : ℝ) ≤ (L).lieFiltrationPlusReal x (r : ℝ) := by
    rw [Submodule.smul_le]
    intro a ha X hX
    exact (L).lieFiltrationReal_le_lieFiltrationPlusReal x (lt_add_one (r : ℝ))
      (smul_mem_lieFiltrationReal_add_one hL ha hX)
  obtain ⟨e, he⟩ := IntegralModel.lieQuotientCoordinates (ι := {s : ℝ≥0 // r < s})
    (P.moyPrasadModel_isSmooth hG hP h x r) (c r)
    (fun s : {s : ℝ≥0 // r < s} => 𝒢 s.1)
    (fun s => P.moyPrasadModel_isSmooth hG hP h x s.1)
    (fun s => P.moyPrasadModelHom hG hP h x s.2.le)
    (fun s => P.moyPrasadSpecialFibreLieDimension hG hP h x s.1) (fun s => c s.1)
    (P.moyPrasadLieFiltrationEquiv hG hZ hU hOrder hP h x r)
    (P.moyPrasadLieFiltrationEquiv_val hG hZ hU hOrder hP h x r) hW hAW (q r)
  have hs : Function.Surjective (algebraMap R₀ k) := by
    rw [IsLocalRing.ResidueField.algebraMap_eq]
    exact IsLocalRing.residue_surjective
  exact ⟨e.extendScalarsOfSurjective hs, he⟩

end Langlands.Geometry.Building.ParahoricBuildingData
