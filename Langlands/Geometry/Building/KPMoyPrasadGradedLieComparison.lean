import Langlands.Geometry.Building.KPLieGradedShift
import Langlands.Geometry.Building.KPMoyPrasadGradedLieCoordinates
import Langlands.Geometry.Building.KPMoyPrasadGradedQuotientDescent
import Langlands.GroupScheme.IntegralModel.LieLatticeConjugation
import Langlands.GroupScheme.Rational.SubquotientSpectralIntegrality

/-! # The reductive quotient action on the Moy–Prasad Lie grades -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Matrix NNReal ValuativeRel
open Langlands.GroupScheme Langlands.BruhatTits.IntegralModels

namespace Langlands.GroupScheme.IntegralModel

variable {R K : Type u} [CommRing R] [IsDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K] [IsLocalRing R]
  {G : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom G.X.hom]

local notation "k" => IsLocalRing.ResidueField R
local notation "k₀" => CommAlgCat.of (CommRingCat.of k) k

local instance (M : IntegralModel R K G) : IsAffine M.specialFibre.X.left :=
  isAffine_of_isAffineHom M.specialFibre.X.hom

/-- In special-fibre coordinates, projecting the reduction of an integral differential
is the action of the reduced section in the quotient representation. -/
theorem lieCoordinateReduction_differential_project
    {M N : IntegralModel R K G} (a : AutomorphicAction M.group N.group)
    {d : ℕ} (c : Lie.FiniteCoordinates N.specialFibre d) {V : Submodule k (Fin d → k)}
    (q : MatrixRepresentation.QuotientRepresentation
      ((a.baseChange (residueBaseMap R)).finiteRepresentation c) V)
    (z : M.integralSections) (X : N.LieModule) :
    q.projection *ᵥ N.lieCoordinateReduction c
        (a.differential (AffineWeil.sectionsCoeffEquiv R M.group z) X) =
      (q.representation.affineMatrix k₀
        (AffineWeil.sectionsCoeffEquiv k M.specialFibre (M.reduction z)) :
          Matrix (Fin q.dimension) (Fin q.dimension) k) *ᵥ
        (q.projection *ᵥ N.lieCoordinateReduction c X) := by
  let aₖ := a.baseChange (residueBaseMap R)
  let zₖ := AffineWeil.sectionsCoeffEquiv k M.specialFibre (M.reduction z)
  let Xₖ := (GenericLie.equiv R N.specialFibre) (N.lieReduction X)
  have hr : N.lieCoordinateReduction c
        (a.differential (AffineWeil.sectionsCoeffEquiv R M.group z) X) =
      (aₖ.finiteRepresentation c).affineAction k₀ zₖ (N.lieCoordinateReduction c X) := by
    change c.equiv k₀ ((GenericLie.equiv R N.specialFibre)
      (N.lieReduction (a.differential (AffineWeil.sectionsCoeffEquiv R M.group z) X))) =
        (aₖ.finiteRepresentation c).affineAction k₀ zₖ (c.equiv k₀ Xₖ)
    rw [lieReduction_differential M N a z X, aₖ.finiteRepresentation_affineAction]
  have hi := q.intertwines k₀ zₖ
  have hm : q.projection.map (algebraMap k k₀) = q.projection := by
    ext i j
    exact Algebra.algebraMap_self_apply (q.projection i j)
  change q.projection.map (algebraMap k k₀) * _ = _ * q.projection.map (algebraMap k k₀) at hi
  rw [hm] at hi
  rw [hr, MatrixRepresentation.affineAction_apply, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hi]

end Langlands.GroupScheme.IntegralModel

namespace Langlands.BruhatTits.IntegralModels.SpecialFibreQuotientData

variable {R K : Type u} [CommRing R] [IsDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K] [IsLocalRing R]
  {G : GroupScheme (Spec (CommRingCat.of K))}
  {D : RelativeComponentModelData R K G} (Q : SpecialFibreQuotientData D)

local notation "k" => IsLocalRing.ResidueField R
local notation "k₀" => CommAlgCat.of (CommRingCat.of k) k

/-- A lift to integral sections recovers the rational matrix of a representation that
factors through the specified special-fibre quotient. -/
theorem lift_parahoricReduction_matrix {M : IntegralModel R K G} (hD : D.neutral = M)
    {n : ℕ} (ρ : MatrixRepresentation Q.quotient (Fin n))
    (σ : MatrixRepresentation M.specialFibre (Fin n))
    (hρ : Q.projection ≫ ρ =
      eqToHom (congrArg (fun N => IntegralModel.specialFibre N) hD) ≫ σ)
    (g : D.neutral.integralPoints) :
    ∃ z : M.integralSections, M.integralPointMap z = (g : rationalPoints G) ∧
      ρ.rationalMatrix (Q.parahoricReduction g) =
        σ.affineMatrix k₀ (AffineWeil.sectionsCoeffEquiv k M.specialFibre (M.reduction z)) := by
  subst M
  obtain ⟨z, rfl⟩ := D.neutralSectionsEquiv.surjective g
  refine ⟨z, rfl, ?_⟩
  rw [Q.parahoricReduction_neutralSectionsEquiv]
  change ρ.rationalMatrix (D.neutral.reduction z ≫ Q.projection.hom.hom) = _
  rw [← ρ.rationalMatrix_restrict]
  change MatrixRepresentation.rationalMatrix
    (Q.projection ≫ ρ : MatrixRepresentation D.neutral.specialFibre (Fin n))
    (D.neutral.reduction z) = _
  simp only [eqToHom_refl, Category.id_comp] at hρ
  rw [hρ, σ.rationalMatrix_eq_affineMatrix]
  congr 1

end Langlands.BruhatTits.IntegralModels.SpecialFibreQuotientData

namespace Langlands.Geometry.Building.ParahoricBuildingData

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  (P : ParahoricBuildingData G) (hG : MoyPrasadModelStatement.{u})
  (hZ : CentralizerModelStatement.{u}) (hU : AffineRootGroupModelStatement.{u})
  (hOrder : MinimalCongruentOrderStatement.{u}) (hP : P.SatisfiesApartmentAxioms)
  (h : P.MinimalCongruentCentralizerOrder) (x : P.Apartment)
  {D : RelativeComponentModelData ↥𝒪[F] F G}
  (hD : D.neutral = P.moyPrasadModel hG hP h x 0)
  (Q : SpecialFibreQuotientData D) (hQ : Q.IsReductiveQuotient)

set_option quotPrecheck false in
local notation "k" => 𝓀[F]
local notation "𝒢" => P.moyPrasadModel hG hP h x
local notation "L" => P.lieFiltrationData hZ hU hOrder hP
local notation "c" => P.moyPrasadSpecialFibreLieCoordinates hG hP h x
local notation "q" => P.moyPrasadSpecialFibreGradedQuotient hG hP h x
local notation "eA" => P.moyPrasadLieFiltrationEquiv hG hZ hU hOrder hP h x
local notation "a" => P.moyPrasadModelAction hG hP h x

set_option maxHeartbeats 550000 in
include hQ hD in
/-- The special-fibre quotient representation recovers the integral-point action on the
constructed Lie grade at each nonnegative depth. -/
theorem moyPrasadGradedLieRepresentation_nonneg (hL : (L).IsPeriodic) (r : ℝ≥0) :
    letI := (L).gradedLieResidueModule hL x (r : ℝ)
    ∃ (n : ℕ) (e : (L).gradedLie x (r : ℝ) ≃ₗ[k] (Fin n → k))
      (ρ : MatrixRepresentation Q.quotient (Fin n)),
      ∀ (g : (L).filtrationStabilizer x) (g' : D.neutral.integralPoints),
        (g : rationalPoints G) = g' → ∀ Y : (L).gradedLie x (r : ℝ),
          e ((L).gradedAdjoint x (r : ℝ) g Y) =
            (ρ.rationalMatrix (Q.parahoricReduction g') : Matrix (Fin n) (Fin n) k) *ᵥ e Y := by
  let _ := (L).gradedLieResidueModule hL x (r : ℝ)
  obtain ⟨e, he⟩ := P.moyPrasadGradedLieCoordinates hG hZ hU hOrder hP h x hL r
  obtain ⟨ρ, hρ⟩ := P.moyPrasadSpecialFibreGradedQuotient_descends hG hP h x hD Q hQ r
  refine ⟨(q r).dimension, e, ρ, ?_⟩
  intro g g' hg Y
  obtain ⟨z, hz, hmat⟩ := Q.lift_parahoricReduction_matrix hD ρ (q r).representation hρ g'
  obtain ⟨Y₀, rfl⟩ := Submodule.Quotient.mk_surjective _ Y
  obtain ⟨X, rfl⟩ := (eA r).surjective Y₀
  let X' := (a r).differential (AffineWeil.sectionsCoeffEquiv ↥𝒪[F] (𝒢 0).group z) X
  have hX' : (eA r X').1 = GenericLie.adjoint ↥𝒪[F] (g : rationalPoints G) (eA r X).1 := by
    rw [P.moyPrasadLieFiltrationEquiv_val hG hZ hU hOrder hP h x r,
      P.moyPrasadLieFiltrationEquiv_val hG hZ hU hOrder hP h x r]
    exact (IntegralModel.lieMap_differential_of_genericConjugation (𝒢 0) (𝒢 r) (a r)
      (P.moyPrasadModelAction_genericPoints hG hP h x r) z X).trans
      (congrArg (fun v => GenericLie.adjoint ↥𝒪[F] v ((𝒢 r).lieMap X)) (hz.trans hg.symm))
  have hY' : (L).gradedAdjoint x (r : ℝ) g (Submodule.Quotient.mk (eA r X)) =
      Submodule.Quotient.mk (eA r X') := by
    change (L).gradedAdjointMap x (r : ℝ) g (Submodule.Quotient.mk (eA r X)) = _
    rw [(L).gradedAdjointMap_mk]
    exact congrArg Submodule.Quotient.mk (Subtype.ext hX'.symm)
  rw [hY', he X', he X, hmat]
  exact IntegralModel.lieCoordinateReduction_differential_project (a r) (c r) (q r) z X

include hQ hD in
/-- The reductive quotient representation on the shifted nonnegative grade gives the
rational adjoint action at any real depth, using the uniformizer shift for coordinates. -/
theorem moyPrasadGradedLieRepresentation (hL : (L).IsPeriodic) (r : ℝ) :
    letI := (L).gradedLieResidueModule hL x r
    ∃ (n : ℕ) (e : (L).gradedLie x r ≃ₗ[k] (Fin n → k))
      (ρ : MatrixRepresentation Q.quotient (Fin n)),
      ∀ (g : (L).filtrationStabilizer x) (g' : D.neutral.integralPoints),
        (g : rationalPoints G) = g' → ∀ Y : (L).gradedLie x r,
          e ((L).gradedAdjoint x r g Y) =
            (ρ.rationalMatrix (Q.parahoricReduction g') : Matrix (Fin n) (Fin n) k) *ᵥ e Y := by
  let _ := (L).gradedLieResidueModule hL x r
  obtain ⟨f, hf⟩ := (L).exists_gradedLieShiftEquiv hL x r
  obtain ⟨n, e, ρ, he⟩ := P.moyPrasadGradedLieRepresentation_nonneg
    hG hZ hU hOrder hP h x hD Q hQ hL (LieFiltrationData.shiftedIndex r)
  refine ⟨n, f.trans e, ρ, fun g g' hg Y => ?_⟩
  rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, hf g Y, he g g' hg (f Y)]

end Langlands.Geometry.Building.ParahoricBuildingData
