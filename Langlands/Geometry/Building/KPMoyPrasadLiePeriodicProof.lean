import Langlands.Geometry.Building.KPMoyPrasadLieLatticeStatements
import Langlands.Geometry.Building.KPMoyPrasadUnramifiedCongruenceProof
import Langlands.GroupScheme.Dilatation.StructureProof
import Langlands.GroupScheme.Dilatation.CongruenceModelBaseChangeProof
import Langlands.GroupScheme.IntegralModel.CongruenceModelLieLatticeProof
import Langlands.Geometry.Building.KPMoyPrasadLieSpanProof

/-! # Periodicity of the lattices `𝔤_{x,r}` (KP 13.3.1)

KP 13.3.1 deduces `𝔤_{x,r+n} = 𝔪ⁿ 𝔤_{x,r}` from Proposition 8.5.16 and Lemma A.5.13. This
module proves the case `n = 1` for the constructed lattices `𝔤_{x,r} = Lie(𝒢_{x,r})` and,
with the span description `moyPrasadLieSpan` (KP 13.3.3), the periodicity of the constructed
`LieFiltrationData`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal ValuativeRel
open Langlands.GroupScheme Langlands.LocalGalois.Separable
open Langlands.GroupScheme.GaloisPointComparison

namespace Langlands.Geometry.Building.ParahoricBuildingData

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  (P : ParahoricBuildingData G)

private instance lieShiftBaseChangeAffineHom :
    IsAffineHom (baseChanged F (UnramifiedClosure F) G).X.hom := by
  change IsAffineHom
    (CategoryTheory.Limits.pullback.snd G.X.hom (baseMap F (UnramifiedClosure F)))
  infer_instance

omit [IsAffineHom G.X.hom] in
/-- The base change of a smooth model to the integers of the maximal unramified extension is
smooth. -/
private theorem baseChangeUnramified_isSmooth' {M : IntegralModel ↥𝒪[F] F G} (hM : M.IsSmooth) :
    M.baseChangeUnramified.IsSmooth := by
  let : Algebra ↥𝒪[F] (fixedFieldIntegers F) :=
    Valuation.HasExtension.instAlgebraInteger
      (vR := ValuativeRel.valuation F) (vA := fixedFieldValuation F)
  let : IsScalarTower ↥𝒪[F] (fixedFieldIntegers F) (inertiaFixedField F) :=
    Valuation.HasExtension.instIsScalarTowerInteger
      (vR := ValuativeRel.valuation F) (vA := fixedFieldValuation F)
  exact M.isSmooth_baseChange (fixedFieldIntegers F) (inertiaFixedField F) hM

variable (hG : MoyPrasadModelStatement.{u}) (hP : P.SatisfiesApartmentAxioms)
  (h : P.MinimalCongruentCentralizerOrder)

/-- **KP 13.3.1 at `n = 1`.** `𝔤_{x,r+1} = 𝔪 𝔤_{x,r}`. -/
theorem moyPrasadLie_add_one (x : P.Apartment) (r : ℝ≥0) :
    P.moyPrasadLie hG hP h x (r + 1) = 𝓂[F] • P.moyPrasadLie hG hP h x r := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[F]
  set M := P.moyPrasadModel hG hP h x r
  have hM : M.IsSmooth := P.moyPrasadModel_isSmooth hG hP h x r
  have hM1 : (M.congruenceModel hϖ ((1 : ℕ+) : ℕ)).IsSmooth :=
    (IntegralModel.dilatationStructure.2 _ _ G M ϖ hϖ hM 1).1
  set L := P.unramifiedApartmentLift.2
  have hpts : (M.congruenceModel hϖ ((1 : ℕ+) : ℕ)).baseChangeUnramified.integralPoints =
      (P.moyPrasadModel hG hP h x (r + 1)).baseChangeUnramified.integralPoints := by
    rw [IntegralModel.baseChangeUnramified_congruenceModel_integralPoints,
      P.moyPrasadModel_unramifiedIntegralPoints hG hP h x (r + 1),
      unramifiedMoyPrasadCongruence F _ L.buildingData L.centralizer_isTorus (L.e x) r
        M.baseChangeUnramified (baseChangeUnramified_isSmooth' hM)
        (P.moyPrasadModel_unramifiedIntegralPoints hG hP h x r) 1, PNat.one_coe, Nat.cast_one]
  have hlie := IntegralModel.lieLattice_eq_of_unramified hM1
    (P.moyPrasadModel_isSmooth hG hP h x (r + 1)) hpts
  rw [IntegralModel.congruenceModelLieLattice _ _ G M ϖ hϖ, PNat.one_coe, pow_one] at hlie
  exact hlie.symm

end Langlands.Geometry.Building.ParahoricBuildingData

namespace Langlands.Geometry.Building

open ParahoricBuildingData

/-- **KP 13.3.1.** The lattices `𝔤_{x,r}` satisfy `𝔤_{x,r+1} = 𝔪 𝔤_{x,r}`, and the constructed
`LieFiltrationData` is periodic. -/
theorem moyPrasadLiePeriodic : MoyPrasadLiePeriodicStatement.{u} := by
  intro F _ _ _ _ G _ P hG hZ hU hOrder hP h
  refine ⟨P.moyPrasadLie_add_one hG hP h, fun x r => ?_⟩
  rw [← moyPrasadLieSpan F G P hG hZ hU hOrder hP h x (r + 1),
    ← moyPrasadLieSpan F G P hG hZ hU hOrder hP h x r]
  exact P.moyPrasadLie_add_one hG hP h x r

end Langlands.Geometry.Building
