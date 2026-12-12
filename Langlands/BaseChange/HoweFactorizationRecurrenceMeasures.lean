import Langlands.BaseChange.CyclicInductionRankTransport
import Langlands.BaseChange.GeneralLinearFiniteAlgebra
import Langlands.BaseChange.IntegralRestrictionMultiplication
import Langlands.BaseChange.NormalizedParabolicConstantTerm
import Langlands.BaseChange.SubfieldCommutantMeasures
import Langlands.BaseChange.SubfieldCommutantTopology
import Langlands.BushnellKutzko.StratumSemilinearTransport
import Langlands.Representation.Unramified.HeckeOperators

/-! # Quotient measures in the tower coordinates of the Howe recurrence -/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange

open BushnellKutzko GeneralLinear JacquetLanglands MeasureTheory QuotientIntegration
  RankinSelberg SubfieldCommutantGroup SubfieldCommutantTopology SubfieldOrbitalReduction
  TraceFormula Unramified
open scoped Matrix

universe u v w z

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

section Coordinates

variable {F : Type u} {D : Type v} {M : Type w} {K : Type z}
  [Field F] [Field D] [Field M] [Field K]
  [Algebra F D] [Algebra F K] [Algebra D K] [IsScalarTower F D K]
  [Algebra D M] [Algebra M K] [IsScalarTower D M K]
  {n t r m : ℕ} (ht : t = m * r) (b : K ≃ₗ[F] (Fin n → F))
  (B : Module.Basis (Fin r) D M) (B' : Module.Basis (Fin m) M K)

private theorem toLin_commutantCoordinates
    [Module D (Fin n → F)] [IsScalarTower F D (Fin n → F)]
    (B₀ : Module.Basis (Fin t) D (Fin n → F)) (g : subfieldCommutant F D n) :
    Matrix.toLin B₀ B₀
      ((subfieldCommutantEquiv.trans (Matrix.GeneralLinearGroup.toLin' B₀).symm) g).val =
        subfieldLinearMap g := by
  let θ := subfieldCommutantEquiv.trans (Matrix.GeneralLinearGroup.toLin' B₀).symm
  have hg : Matrix.GeneralLinearGroup.toLin' B₀ (θ g) = subfieldCommutantEquiv g :=
    (Matrix.GeneralLinearGroup.toLin' B₀).apply_symm_apply _
  apply LinearMap.ext
  intro v
  rw [Matrix.toLin_apply]
  have hv := congrArg (fun u : (Module.End D (Fin n → F))ˣ => u.val v) hg
  change (Matrix.GeneralLinearGroup.toLin' B₀ (θ g)).toLinearEquiv v = _ at hv
  rw [Matrix.GeneralLinearGroup.toLin'_apply, Fintype.linearCombination_apply] at hv
  exact hv

private theorem scalar_mul_restriction_in_commutant (δ : Dˣ) (a : Kˣ) :
    let V := Fin n → F
    let : Module D V := b.symm.toAddEquiv.module D
    let : IsScalarTower F D V := b.symm.isScalarTower D
    let bD : V ≃ₗ[D] K := b.symm.toAddEquiv.linearEquiv D
    let B₀ := ((restrictionTowerBasis B B').map bD.symm).reindex (finCongr ht).symm
    let C := subfieldCommutant F D n
    let θ₀ := subfieldCommutantEquiv.trans (Matrix.GeneralLinearGroup.toLin' B₀).symm
    let z₀ := restrictionEmbeddingAtRank B ht (multiplicationMatrix B' a)
    Matrix.GeneralLinearGroup.toLin.symm
      (unitsConj b (subfieldUnits F K K (Units.map (algebraMap D K).toMonoidHom δ * a))) =
        ((subfieldScalar δ * θ₀.symm z₀ : C) : GeneralLinear n F) := by
  intro V _ _ bD B₀ C θ₀ z₀
  let BC := restrictionTowerBasis B B'
  let L : V →ₗ[D] V :=
    bD.symm.toLinearMap.comp ((Algebra.lmul D K (a : K)).comp bD.toLinearMap)
  have hz : z₀.val = LinearMap.toMatrix B₀ B₀ L := by
    change (restrictionEmbeddingAtRank B ht (multiplicationMatrix B' a)).val = _
    rw [restrictionEmbeddingAtRank, MonoidHom.comp_apply, restrictionEmbedding_eq_multiplicationMatrix]
    apply Matrix.ext
    intro i j
    change Algebra.leftMulMatrix BC (a : K) (finCongr ht i) (finCongr ht j) = _
    rw [Algebra.leftMulMatrix_eq_repr_mul, LinearMap.toMatrix_apply]
    simp only [B₀, Module.Basis.repr_reindex_apply, Module.Basis.reindex_apply,
      Module.Basis.map_repr, Module.Basis.map_apply, Equiv.symm_symm]
    change BC.repr ((a : K) * BC (finCongr ht j)) (finCongr ht i) =
      BC.repr (bD (bD.symm ((a : K) * bD (bD.symm (BC (finCongr ht j)))))) (finCongr ht i)
    simp only [LinearEquiv.apply_symm_apply]
  have hL : subfieldLinearMap (θ₀.symm z₀) = L := by
    have h := toLin_commutantCoordinates B₀ (θ₀.symm z₀)
    change Matrix.toLin B₀ B₀ (θ₀ (θ₀.symm z₀)).val = _ at h
    rw [MulEquiv.apply_symm_apply, hz, Matrix.toLin_toMatrix] at h
    exact h.symm
  apply Matrix.GeneralLinearGroup.toLin.injective
  rw [MulEquiv.apply_symm_apply, Subgroup.coe_mul, coe_subfieldScalar,
    map_mul Matrix.GeneralLinearGroup.toLin,
    MulEquiv.apply_symm_apply]
  apply Units.ext
  apply LinearMap.ext
  intro v
  change b (((algebraMap D K (δ : D)) * (a : K)) * b.symm v) =
    (δ : D) • subfieldLinearMap (θ₀.symm z₀) v
  rw [hL]
  change bD.symm (((algebraMap D K (δ : D)) * (a : K)) * bD v) =
    (δ : D) • bD.symm ((a : K) * bD v)
  rw [← map_smul, Algebra.smul_def, mul_assoc]

end Coordinates

/-- In the tower coordinates of the compact germ descent, choose a lower
group Haar of mass one and a quotient compatible with the upper centralizer Haar. -/
def HoweFactorizationRecurrenceMeasuresStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : PadicField.{u} p) (D : PadicField.{v} p)
    [Algebra F.Carrier D.Carrier] [IsScalarTower (Padic p) F.Carrier D.Carrier]
    (M : Type w) (K : Type z) [Field M] [Field K]
    [Algebra F.Carrier K] [Algebra D.Carrier K] [IsScalarTower F.Carrier D.Carrier K]
    [Algebra D.Carrier M] [Algebra M K] [IsScalarTower D.Carrier M K]
    (n t r m : ℕ) (ht : t = m * r) (b : K ≃ₗ[F.Carrier] (Fin n → F.Carrier))
    (B : Module.Basis (Fin r) D.Carrier M) (B' : Module.Basis (Fin m) M K)
    (δ : D.Carrierˣ) (a : Kˣ),
    let V := Fin n → F.Carrier
    let : Module D.Carrier V := b.symm.toAddEquiv.module D.Carrier
    let : IsScalarTower F.Carrier D.Carrier V := b.symm.isScalarTower D.Carrier
    let bD : V ≃ₗ[D.Carrier] K := b.symm.toAddEquiv.linearEquiv D.Carrier
    let B₀ := ((restrictionTowerBasis B B').map bD.symm).reindex (finCongr ht).symm
    let C := subfieldCommutant F.Carrier D.Carrier n
    let G := GeneralLinear n F.Carrier
    let H := GeneralLinear t D.Carrier
    letI : MeasurableSpace G := heckeGeneralLinearMeasurable F n
    letI : BorelSpace G := heckeGeneralLinearBorel F n
    letI : MeasurableSpace H := heckeGeneralLinearMeasurable D t
    letI : BorelSpace H := heckeGeneralLinearBorel D t
    let θ₀ := subfieldCommutantEquiv.trans (Matrix.GeneralLinearGroup.toLin' B₀).symm
    let z₀ := restrictionEmbeddingAtRank B ht (multiplicationMatrix B' a)
    let γ := Matrix.GeneralLinearGroup.toLin.symm
      (unitsConj b (subfieldUnits F.Carrier K K (Units.map (algebraMap D.Carrier K).toMonoidHom δ * a)))
    IsRegularSemisimple γ →
    ∀ (μT : Measure (glCentralizer γ)) [μT.IsHaarMeasure] [μT.IsMulRightInvariant],
      ∃ (μ' : Measure H) (_ : μ'.IsHaarMeasure) (_ : μ'.IsMulRightInvariant)
        (μT₀ : Measure (glCentralizer z₀)) (_ : μT₀.IsHaarMeasure)
        (_ : μT₀.IsMulRightInvariant) (ν₀ : Measure (LeftQuotient (glCentralizer z₀))),
        μ' (standardMaximalCompact D.Carrier t) = 1 ∧
        IsCompatible (glCentralizer z₀) μ' μT₀ ν₀ ∧
        μT.map Subtype.val =
          μT₀.map (fun x : glCentralizer z₀ => ((θ₀.symm x.val : C) : G))

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 2048 in
theorem howeFactorizationRecurrenceMeasures : HoweFactorizationRecurrenceMeasuresStatement.{u,v,w,z} := by
  intro p _ F D _ _ M K _ _ _ _ _ _ _ _ n t r m ht b B B' δ a
    V _ _ bD B₀ C G H θ₀ z₀ γ hγ μT _ _
  let : MeasurableSpace G := heckeGeneralLinearMeasurable F n
  let : BorelSpace G := heckeGeneralLinearBorel F n
  let : MeasurableSpace H := heckeGeneralLinearMeasurable D t
  let : BorelSpace H := heckeGeneralLinearBorel D t
  let : T2Space H := LocalFieldTopology.generalLinear_t2Space D.Carrier t
  let : LocallyCompactSpace H := LocalFieldTopology.generalLinear_locallyCompactSpace D.Carrier t
  let : SecondCountableTopology H :=
    LocalFieldTopology.generalLinear_secondCountableTopology D.Carrier t
  let : IsModuleTopology (Padic p) F.Carrier := F.canonicalTopologicalData.moduleTopology
  let : IsModuleTopology (Padic p) D.Carrier := D.canonicalTopologicalData.moduleTopology
  have heq₀ : γ = ((subfieldScalar δ * θ₀.symm z₀ : C) : G) :=
    scalar_mul_restriction_in_commutant ht b B B' δ a
  let θ := continuousMulEquivOfToLin (Padic p) B₀ θ₀ (toLin_commutantCoordinates B₀)
  have heq : γ = ((subfieldScalar δ * θ.symm z₀ : C) : G) := heq₀
  let S : OpenSubgroup H :=
    ⟨standardMaximalCompact D.Carrier t, isOpen_standardMaximalCompact D.Carrier t⟩
  have hS : IsCompact (S : Set H) := isCompact_standardMaximalCompact D.Carrier t
  let μ' := normalizedCompactOpenHaar S hS
  let : μ'.IsHaarMeasure := normalizedCompactOpenHaar_isHaar S hS
  let : μ'.IsMulRightInvariant := generalLinear_haar_rightInvariant D.Carrier t μ'
  obtain ⟨μT₀, hμT₀, hRight, ν₀, hν₀, hmap⟩ :=
    subfieldCommutantMeasures F.Carrier D.Carrier n t θ δ z₀ γ heq hγ μ' μT
  exact ⟨μ', inferInstance, inferInstance, μT₀, hμT₀, hRight, ν₀,
    normalizedCompactOpenHaar_self S hS, hν₀, hmap⟩

#check HoweFactorizationRecurrenceMeasuresStatement.{u,v,w,z}

end Langlands.BaseChange
