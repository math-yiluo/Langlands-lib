import Langlands.BaseChange.HoweFactorizationMultiplicationDiagram
import Langlands.BaseChange.HoweFactorizationRecurrenceMeasureComparison
import Langlands.BaseChange.SubfieldCommutantTopology

/-! # Matching the centralizer measures in two Howe descents -/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange

open JacquetLanglands MeasureTheory QuotientIntegration SubfieldCommutantGroup
  SubfieldCommutantTopology TraceFormula Unramified

universe u v

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearT2
  heckeGeneralLinearMeasurable heckeGeneralLinearBorel

/-- In the canonical local field topologies, restriction at a prescribed
rank is continuous. -/
theorem continuous_restrictionEmbeddingAtRank
    {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (E : PadicField.{v} p)
    [Algebra F.Carrier E.Carrier] [IsScalarTower (Padic p) F.Carrier E.Carrier]
    {n m d : ℕ} (h : n = m * d) (B : Module.Basis (Fin d) F.Carrier E.Carrier) :
    Continuous (restrictionEmbeddingAtRank B h) := by
  subst n
  rw [restrictionEmbeddingAtRank_refl]
  let : IsModuleTopology F.Carrier E.Carrier := PadicField.padicTowerModuleTopology p F E
  exact (isClosedEmbedding_restrictionEmbedding B).continuous

/-- The inverse commutant chart followed by inclusion is a measurable
embedding of the lower general linear group into the upper one. -/
theorem measurableEmbedding_subfieldCommutantBasisLift
    {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (D : PadicField.{v} p)
    [Algebra F.Carrier D.Carrier] [IsScalarTower (Padic p) F.Carrier D.Carrier]
    {n t : ℕ} [Module D.Carrier (Fin n → F.Carrier)]
    [IsScalarTower F.Carrier D.Carrier (Fin n → F.Carrier)]
    (B : Module.Basis (Fin t) D.Carrier (Fin n → F.Carrier)) :
    let C := subfieldCommutant F.Carrier D.Carrier n
    let θ := subfieldCommutantEquiv.trans (Matrix.GeneralLinearGroup.toLin' B).symm
    MeasurableEmbedding (fun x : GeneralLinear t D.Carrier =>
      ((θ.symm x : C) : GeneralLinear n F.Carrier)) := by
  intro C θ
  let : IsModuleTopology (Padic p) F.Carrier := F.canonicalTopologicalData.moduleTopology
  let : IsModuleTopology (Padic p) D.Carrier := D.canonicalTopologicalData.moduleTopology
  have hθ (g : C) : Matrix.toLin B B (θ g).val = subfieldLinearMap g := by
    have hg : Matrix.GeneralLinearGroup.toLin' B (θ g) = subfieldCommutantEquiv g :=
      (Matrix.GeneralLinearGroup.toLin' B).apply_symm_apply _
    apply LinearMap.ext
    intro x
    rw [Matrix.toLin_apply]
    have hx := congrArg (fun u : (Module.End D.Carrier (Fin n → F.Carrier))ˣ => u.val x) hg
    change (Matrix.GeneralLinearGroup.toLin' B (θ g)).toLinearEquiv x = _ at hx
    rw [Matrix.GeneralLinearGroup.toLin'_apply, Fintype.linearCombination_apply] at hx
    exact hx
  let e := continuousMulEquivOfToLin (Padic p) B θ hθ
  have hC : IsClosed (C : Set (GeneralLinear n F.Carrier)) := isClosed_subfieldCommutant
  exact hC.isClosedEmbedding_subtypeVal.measurableEmbedding.comp e.symm.toHomeomorph.measurableEmbedding

/-- Equality of the upper centralizer measures after restriction in adapted
coordinates gives equality of the lower measures after restriction, provided
the lower multiplication matrices correspond under the field transport. -/
def HoweFactorizationRecurrenceMeasureMatchingStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : PadicField.{u} p) (E D M Q : PadicField.{v} p)
    (R K : Type v) [Field R] [Field K]
    [Algebra F.Carrier E.Carrier] [IsScalarTower (Padic p) F.Carrier E.Carrier]
    [Algebra F.Carrier D.Carrier] [IsScalarTower (Padic p) F.Carrier D.Carrier]
    [Algebra E.Carrier Q.Carrier] [IsScalarTower (Padic p) E.Carrier Q.Carrier]
    [Algebra D.Carrier M.Carrier] [IsScalarTower (Padic p) D.Carrier M.Carrier]
    [Algebra F.Carrier K] [Algebra E.Carrier K] [IsScalarTower F.Carrier E.Carrier K]
    [Algebra D.Carrier K] [IsScalarTower F.Carrier D.Carrier K]
    [Algebra Q.Carrier K] [IsScalarTower E.Carrier Q.Carrier K]
    [Algebra M.Carrier K] [IsScalarTower D.Carrier M.Carrier K]
    [Algebra Q.Carrier R] [Algebra R K] [IsScalarTower Q.Carrier R K]
    {n m d t l r r₀ : ℕ} (hn : n = m * d) (ht : t = l * r) (ht₀ : l = l * r₀)
    (BFE : Module.Basis (Fin d) F.Carrier E.Carrier)
    (BE : Module.Basis (Fin m) E.Carrier K)
    (B : Module.Basis (Fin r) D.Carrier M.Carrier)
    (B' : Module.Basis (Fin l) M.Carrier K)
    (B₀ : Module.Basis (Fin r₀) Q.Carrier R)
    (B₀' : Module.Basis (Fin l) R K)
    (bF : K ≃ₗ[F.Carrier] (Fin n → F.Carrier)) (bE : K ≃ₗ[E.Carrier] (Fin m → E.Carrier)),
    let GF := GeneralLinear n F.Carrier
    let GE := GeneralLinear m E.Carrier
    let H := GeneralLinear t D.Carrier
    let L := GeneralLinear l M.Carrier
    let H₀ := GeneralLinear l Q.Carrier
    let VF := Fin n → F.Carrier
    let VE := Fin m → E.Carrier
    let : Module D.Carrier VF := bF.symm.toAddEquiv.module D.Carrier
    let : IsScalarTower F.Carrier D.Carrier VF := bF.symm.isScalarTower D.Carrier
    let : Module Q.Carrier VE := bE.symm.toAddEquiv.module Q.Carrier
    let : IsScalarTower E.Carrier Q.Carrier VE := bE.symm.isScalarTower Q.Carrier
    let bD : VF ≃ₗ[D.Carrier] K := bF.symm.toAddEquiv.linearEquiv D.Carrier
    let bQ : VE ≃ₗ[Q.Carrier] K := bE.symm.toAddEquiv.linearEquiv Q.Carrier
    let CF := subfieldCommutant F.Carrier D.Carrier n
    let CE := subfieldCommutant E.Carrier Q.Carrier m
    let AF := ((restrictionTowerBasis B B').map bD.symm).reindex (finCongr ht).symm
    let AE := ((restrictionTowerBasis B₀ B₀').map bQ.symm).reindex (finCongr ht₀).symm
    let θF := subfieldCommutantEquiv.trans (Matrix.GeneralLinearGroup.toLin' AF).symm
    let θE := subfieldCommutantEquiv.trans (Matrix.GeneralLinearGroup.toLin' AE).symm
    let jF : H → GF := fun x => ((θF.symm x : CF) : GF)
    let jE : H₀ → GE := fun x => ((θE.symm x : CE) : GE)
    let BF := (restrictionTowerBasis BFE BE).reindex (finCongr hn).symm
    let kF := Matrix.GeneralLinearGroup.toLin.symm
      (LinearMap.GeneralLinearGroup.ofLinearEquiv (BF.equivFun.symm.trans bF))
    let kE := Matrix.GeneralLinearGroup.toLin.symm
      (LinearMap.GeneralLinearGroup.ofLinearEquiv (BE.equivFun.symm.trans bE))
    let ι : GE → GF := fun g =>
      MulAut.conj kF (restrictionEmbeddingAtRank BFE hn ((MulAut.conj kE).symm g))
    let ρ := restrictionEmbeddingAtRank B ht
    let ρ₀ := restrictionEmbeddingAtRank B₀ ht₀
    ∀ (φ : L ≃ₜ* H₀) (y : Kˣ) (zF : GF) (zE : GE),
    let x := multiplicationMatrix B' y
    let e := twistedCentralizerEquiv φ (.id _) (.id _) (fun _ => rfl) x
    IsRegularSemisimple x →
    (∀ a : Kˣ, ρ₀ (multiplicationMatrix B₀' a) = φ (multiplicationMatrix B' a)) →
    ∀ (μF : Measure (glCentralizer zF)) (μE : Measure (glCentralizer zE))
      (μ : Measure (glCentralizer (ρ x))) (μ₀ : Measure (glCentralizer (φ x))),
    μF.map Subtype.val = μE.map (fun s : glCentralizer zE => ι s.val) →
    μF.map Subtype.val = μ.map (fun s : glCentralizer (ρ x) => jF s.val) →
    μE.map Subtype.val = μ₀.map (fun s : glCentralizer (φ x) => jE s.val) →
    μ.map Subtype.val = (μ₀.map e.symm).map (fun s : glCentralizer x => ρ s.val)

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 2048 in
theorem howeFactorizationRecurrenceMeasureMatching :
    HoweFactorizationRecurrenceMeasureMatchingStatement.{u,v} := by
  intro p _ F E D M Q R K _ _
    _ _ _ _ _ _ _ _
    _ _ _ _ _ _ _ _ _
    _ _ _
    n m d t l r r₀ hn ht ht₀ BFE BE B B' B₀ B₀' bF bE GF GE H L H₀ VF VE _ _ _ _
    bD bQ CF CE AF AE θF θE jF jE BF kF kE ι ρ ρ₀ φ y zF zE x e hreg hmat
    μF μE μ μ₀ hupper hF hE
  have hJF : MeasurableEmbedding jF := measurableEmbedding_subfieldCommutantBasisLift F D AF
  have hJE : MeasurableEmbedding jE := measurableEmbedding_subfieldCommutantBasisLift E Q AE
  have hρ : Measurable ρ := (continuous_restrictionEmbeddingAtRank D M ht B).measurable
  have hι : Measurable ι := by
    have hback : Continuous (fun g : GE => kE⁻¹ * g * kE) :=
      (continuous_const.mul continuous_id).mul continuous_const
    have hres := (continuous_restrictionEmbeddingAtRank F E hn BFE).comp hback
    exact ((continuous_const.mul hres).mul continuous_const).measurable
  refine howeFactorizationRecurrenceMeasureComparison D.Carrier M.Carrier Q.Carrier K GF t l
    φ ρ hρ jF hJF (ι ∘ jE) B' y hreg (fun a => ?_) μ μ₀ ?_
  · have hleft := howeFactorizationRecurrenceCoordinates ht B B' bF a
    have hright := howeFactorizationRecurrenceCoordinates ht₀ B₀ B₀' bE a
    change jF (ρ (multiplicationMatrix B' a)) = _ at hleft
    change jE (ρ₀ (multiplicationMatrix B₀' a)) = _ at hright
    change jF (ρ (multiplicationMatrix B' a)) = ι (jE (φ (multiplicationMatrix B' a)))
    rw [hleft, ← hmat a, hright]
    exact (howeFactorizationMultiplicationDiagram hn BFE BE bF bE a).symm
  · have hleft : μE.map (fun s : glCentralizer zE => ι s.val) = (μE.map Subtype.val).map ι := by
      rw [Measure.map_map hι measurable_subtype_coe]
      rfl
    rw [← hF, hupper, hleft, hE]
    change (μ₀.map (jE ∘ Subtype.val)).map ι = μ₀.map (ι ∘ (jE ∘ Subtype.val))
    exact Measure.map_map hι (hJE.measurable.comp measurable_subtype_coe)

#check HoweFactorizationRecurrenceMeasureMatchingStatement.{u,v}

end Langlands.BaseChange
