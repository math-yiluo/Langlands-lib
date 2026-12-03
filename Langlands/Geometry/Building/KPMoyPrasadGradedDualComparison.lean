import Langlands.Geometry.Building.KPMoyPrasadGradedLieComparison
import Langlands.Geometry.Building.KPLieFiltrationLeftContinuity
import Langlands.Geometry.Building.PositiveDepth.LeftContinuityProof
import Langlands.GroupScheme.Reductive.InvariantLinearForm

/-! # The reductive quotient action on the dual Moy–Prasad Lie grades -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Matrix NNReal ValuativeRel
open Langlands.GroupScheme Langlands.BruhatTits.IntegralModels

namespace Langlands.Geometry.Building.ParahoricBuildingData

private theorem dual_rationalMatrix_evaluation {k : Type u} [Field k]
    {H : GroupScheme (Spec (CommRingCat.of k))} {n : ℕ}
    (ρ : MatrixRepresentation H (Fin n)) (p : rationalPoints H) (w v : Fin n → k) :
    dotProductEquiv k (Fin n) ((ρ.dual.rationalMatrix p : Matrix (Fin n) (Fin n) k) *ᵥ w) v =
      dotProductEquiv k (Fin n) w ((ρ.rationalMatrix p⁻¹ : Matrix (Fin n) (Fin n) k) *ᵥ v) := by
  change ((ρ.dual.rationalMatrix p : Matrix (Fin n) (Fin n) k) *ᵥ w) ⬝ᵥ v =
    w ⬝ᵥ ((ρ.rationalMatrix p⁻¹ : Matrix (Fin n) (Fin n) k) *ᵥ v)
  rw [MatrixRepresentation.dual_rationalMatrix, GeneralLinear.matrixContragredient_coe, map_inv,
    dotProduct_comm, Matrix.dotProduct_transpose_mulVec]

private theorem dualRepresentation_of_pairing {k : Type u} [Field k]
    {H : GroupScheme (Spec (CommRingCat.of k))}
    {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    {A B C : Type*} [Group A] [Group B] [Group C]
    (i : A →* C) (j : B →* C) (red : B →* rationalPoints H)
    (d : W ≃ₗ[k] Module.Dual k V) (act : A → V → V) (dualAct : A → W → W)
    (hPair : ∀ g Y Z, d (dualAct g Y) Z = d Y (act g⁻¹ Z))
    (hLie : ∃ (n : ℕ) (e : V ≃ₗ[k] (Fin n → k)) (ρ : MatrixRepresentation H (Fin n)),
      ∀ g g', i g = j g' → ∀ Z,
        e (act g Z) = (ρ.rationalMatrix (red g') : Matrix (Fin n) (Fin n) k) *ᵥ e Z) :
    ∃ (n : ℕ) (f : W ≃ₗ[k] (Fin n → k)) (σ : MatrixRepresentation H (Fin n)),
      ∀ g g', i g = j g' → ∀ Y,
        f (dualAct g Y) = (σ.rationalMatrix (red g') : Matrix (Fin n) (Fin n) k) *ᵥ f Y := by
  obtain ⟨n, e, ρ, he⟩ := hLie
  let b := dotProductEquiv k (Fin n)
  let f := (d.trans e.symm.dualMap).trans b.symm
  have hf (Y : W) (Z : V) : b (f Y) (e Z) = d Y Z := by
    change b (b.symm (e.symm.dualMap (d Y))) (e Z) = d Y Z
    rw [b.apply_symm_apply, LinearEquiv.dualMap_apply, e.symm_apply_apply]
  refine ⟨n, f, ρ.dual, fun g g' hg Y => ?_⟩
  apply b.injective
  apply LinearMap.ext
  intro w
  obtain ⟨Z, rfl⟩ := e.surjective w
  have hInv : i g⁻¹ = j (g')⁻¹ := by
    rw [map_inv i, map_inv j, hg]
  have hAct := he g⁻¹ (g')⁻¹ hInv Z
  rw [map_inv red] at hAct
  calc
    b (f (dualAct g Y)) (e Z) = d (dualAct g Y) Z := hf _ _
    _ = d Y (act g⁻¹ Z) := hPair g Y Z
    _ = b (f Y) (e (act g⁻¹ Z)) := (hf _ _).symm
    _ = b (f Y) ((ρ.rationalMatrix (red g')⁻¹ : Matrix (Fin n) (Fin n) k) *ᵥ e Z) :=
      congrArg (b (f Y)) hAct
    _ = b ((ρ.dual.rationalMatrix (red g') : Matrix (Fin n) (Fin n) k) *ᵥ f Y) (e Z) :=
      (dual_rationalMatrix_evaluation ρ (red g') (f Y) (e Z)).symm

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]

set_option quotPrecheck false in
local notation "k" => 𝓀[F]

variable
  (P : ParahoricBuildingData G) (hG : MoyPrasadModelStatement.{u})
  (hZ : CentralizerModelStatement.{u}) (hU : AffineRootGroupModelStatement.{u})
  (hOrder : MinimalCongruentOrderStatement.{u}) (hP : P.SatisfiesApartmentAxioms)
  (h : P.MinimalCongruentCentralizerOrder) (x : P.Apartment)
  {D : RelativeComponentModelData ↥𝒪[F] F G}
  (hD : D.neutral = P.moyPrasadModel hG hP h x 0)
  (Q : SpecialFibreQuotientData D) (hQ : Q.IsReductiveQuotient)

local notation "L" => P.lieFiltrationData hZ hU hOrder hP

include hG h in
private theorem constructedLieFiltration_leftContinuous (hL : (L).IsPeriodic) (t : ℝ) :
    (L).IsLeftContinuousAt x t := by
  apply LieFiltrationData.isLeftContinuousAt_of_lieFiltration hL _ t
  intro r hr
  obtain ⟨s, hs, hEq⟩ := moyPrasadLieLeftContinuity F G P hG hP h x r hr
  refine ⟨(s : ℝ), NNReal.coe_lt_coe.2 hs, fun u hsu hu => ?_⟩
  exact ((moyPrasadLieSpan F G P hG hZ hU hOrder hP h x u).symm.trans
    ((hEq u (NNReal.coe_lt_coe.1 hsu) hu).trans
      (moyPrasadLieSpan F G P hG hZ hU hOrder hP h x r))).le

include hG h in
private theorem constructedLieFiltration_isLattice (t : ℝ) :
    Submodule.IsLattice F ((L).lieFiltrationReal x t) := by
  let s := LieFiltrationData.shiftedIndex t
  let _ : Submodule.IsLattice F ((L).lieFiltration x s) :=
    (moyPrasadLieSpan F G P hG hZ hU hOrder hP h x s) ▸ P.moyPrasadLie_isLattice hG hP h x s
  exact LieFiltrationData.lieFiltrationReal_isLattice_of_shiftedIndex x t

include hD hQ in
/-- The contragredient of the opposite-depth Lie representation realizes the coadjoint
action on the dual grade in the coordinates furnished by the residue pairing. -/
theorem moyPrasadGradedDualRepresentation (hL : (L).IsPeriodic) (r : ℝ) :
    letI := (L).dualGradedLieResidueModule hL x r
    ∃ (n : ℕ) (e : ↥((L).dualGradedLie x r) ≃ₗ[k] (Fin n → k))
      (ρ : MatrixRepresentation Q.quotient (Fin n)),
      ∀ (g : (L).filtrationStabilizer x) (g' : D.neutral.integralPoints),
        (g : rationalPoints G) = g' → ∀ Y : ↥((L).dualGradedLie x r),
          e ((L).dualGradedAdjoint x r g Y) =
            (ρ.rationalMatrix (Q.parahoricReduction g') : Matrix (Fin n) (Fin n) k) *ᵥ e Y := by
  have hc := constructedLieFiltration_leftContinuous P hG hZ hU hOrder hP h x hL (-r)
  let _ := constructedLieFiltration_isLattice P hG hZ hU hOrder hP h x (-r)
  let _ := (L).gradedLieResidueModule hL x (-r)
  let _ := (L).dualGradedLieResidueModule hL x r
  exact dualRepresentation_of_pairing ((L).filtrationStabilizer x).subtype
    D.neutral.integralPoints.subtype Q.parahoricReduction
    ((L).dualGradedLieResidueEquiv hL x r hc)
    (fun g Z => (L).gradedAdjoint x (-r) g Z) (fun g Y => (L).dualGradedAdjoint x r g Y)
    ((L).dualGradedLieLinearEquiv_dualGradedAdjoint hL x r hc)
    (P.moyPrasadGradedLieRepresentation hG hZ hU hOrder hP h x hD Q hQ hL (-r))

end Langlands.Geometry.Building.ParahoricBuildingData
