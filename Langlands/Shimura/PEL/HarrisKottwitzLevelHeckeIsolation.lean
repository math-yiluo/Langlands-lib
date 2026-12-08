import Langlands.Shimura.PEL.HarrisKottwitzFiniteLevelSpectrum
import Langlands.Shimura.LevelHeckeIsolatingElement

/-! # Finite Hecke isolation for Harris traces -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory MeasureTheory.Measure NumberField
open scoped CategoryTheory.MonObj NNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 12000000
set_option maxRecDepth 8192

namespace Langlands.Shimura.LevelHecke

open Langlands.Algebra.CyclicLift

private theorem exists_traceIndicator {G U : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [AddCommGroup U] [Module ℂ U] (K : CompactOpenLevel G)
    (π : Representation ℂ G U) (hπ : IsAdmissible π) (hπi : π.IsIrreducible)
    (hfix : fixedVectors π K.subgroup ≠ ⊥) {I : Type*} [Fintype I] {V : I → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)] (τ : ∀ i, Representation ℂ G (V i))
    (hτ : ∀ i, IsAdmissible (τ i)) (hτi : ∀ i, (τ i).IsIrreducible)
    (hK : ∀ i, fixedVectors (τ i) K.subgroup ≠ ⊥) :
    ∃ a : LevelHeckeAlgebra ℂ K.subgroup, ∀ i,
      (Nonempty (π.Equiv (τ i)) →
        LinearMap.trace ℂ (fixedVectors (τ i) K.subgroup) (Algebra.lsmul ℂ ℂ _ a) = 1) ∧
      (¬ Nonempty (π.Equiv (τ i)) →
        LinearMap.trace ℂ (fixedVectors (τ i) K.subgroup) (Algebra.lsmul ℂ ℂ _ a) = 0) := by
  classical
  let H := LevelHeckeAlgebra ℂ K.subgroup
  let P := fixedVectors π K.subgroup
  let B i := fixedVectors (τ i) K.subgroup
  have : Module.Finite ℂ P := hπ.2 K.openSubgroup
  have (i : I) : Module.Finite ℂ (B i) := (hτ i).2 K.openSubgroup
  have : IsSimpleModule H P := isSimpleModule_fixedVectors K π hπ.1 hπi hfix
  have (i : I) : IsSimpleModule H (B i) :=
    isSimpleModule_fixedVectors K (τ i) (hτ i).1 (hτi i) (hK i)
  have : IsSemisimpleModule H (P × ∀ i, B i) := by
    have hs := IsSemisimpleModule.sup (IsSemisimpleModule.range (LinearMap.inl H P (∀ i, B i)))
      (IsSemisimpleModule.range (LinearMap.inr H P (∀ i, B i)))
    rw [LinearMap.sup_range_inl_inr] at hs
    exact IsSemisimpleModule.congr Submodule.topEquiv.symm
  have : Nontrivial P := IsSimpleModule.nontrivial H P
  obtain ⟨u, hu⟩ := exists_ne (0 : P)
  have hcyc (x : P) : ∃ a : H, a • u = x := IsSimpleModule.toSpanSingleton_surjective H hu x
  obtain ⟨σ, hσu, hσ⟩ := cyclicLift (k := ℂ) (LinearMap.inl H P (∀ i, B i)) u
    inferInstance inferInstance LinearMap.inl_injective hcyc
  obtain ⟨ℓ, hℓ⟩ := Module.Projective.exists_dual_eq_one ℂ hu
  obtain ⟨b, hb⟩ := (surjective_action_of_simple_of_isAlgClosed (A := H) (P := P))
    (ℓ.smulRight u)
  let a : H := σ u * b
  have ha : Algebra.lsmul ℂ ℂ P a = ℓ.smulRight u := by
    apply LinearMap.ext
    intro x
    change (σ u * b) • x = ℓ x • u
    have hbx : b • x = ℓ x • u := LinearMap.congr_fun hb x
    rw [mul_smul, hbx, smul_comm, hσu]
  have ht : LinearMap.trace ℂ P (Algebra.lsmul ℂ ℂ P a) = 1 := by
    rw [ha, LinearMap.trace_smulRight, hℓ]
  refine ⟨a, fun i => ⟨?_, ?_⟩⟩
  · rintro ⟨e⟩
    let eK : P ≃ₗ[H] B i :=
      { toFun := fixedVectorsEquiv e K.subgroup
        invFun := (fixedVectorsEquiv e K.subgroup).symm
        left_inv := (fixedVectorsEquiv e K.subgroup).left_inv
        right_inv := (fixedVectorsEquiv e K.subgroup).right_inv
        map_add' := (fixedVectorsEquiv e K.subgroup).map_add
        map_smul' := fun r x =>
          fixedVectorsMap_heckeAct e.toIntertwiningMap K.subgroup K.subgroup r x }
    have he : (eK.restrictScalars ℂ).conj (Algebra.lsmul ℂ ℂ P a) =
        Algebra.lsmul ℂ ℂ (B i) a := by
      apply LinearMap.ext
      intro y
      change eK (a • eK.symm y) = a • y
      rw [map_smul, LinearEquiv.apply_symm_apply]
    change LinearMap.trace ℂ (B i) (Algebra.lsmul ℂ ℂ (B i) a) = 1
    rw [← he, LinearMap.trace_conj', ht]
  · intro hn
    have hz (y : B i) : a • y = 0 := by
      let f : P →ₗ[H] B i :=
        { toFun := fun x => σ x • (b • y)
          map_add' := fun x x' => by rw [map_add, add_smul]
          map_smul' := fun r x => by
            have hh := congrFun (congrArg Prod.snd
              (hσ r x (0, Pi.single (M := fun j => ↥(B j)) i (b • y)))) i
            change (σ (r • x) - r * σ x) • (Pi.single (M := fun j => ↥(B j)) i (b • y)) i = 0 at hh
            rw [Pi.single_eq_same, sub_smul, mul_smul, sub_eq_zero] at hh
            exact hh }
      have hf : f = 0 := f.bijective_or_eq_zero.resolve_left fun hb =>
        hn (equiv_of_fixedVectors_equiv K π (τ i) hπ.1 (hτ i).1 hfix
          (LinearEquiv.ofBijective f hb))
      change (σ u * b) • y = 0
      rw [mul_smul]
      exact LinearMap.congr_fun hf u
    have hz' : Algebra.lsmul ℂ ℂ (B i) a = 0 := LinearMap.ext hz
    change LinearMap.trace ℂ (B i) (Algebra.lsmul ℂ ℂ (B i) a) = 0
    rw [hz', map_zero]

end Langlands.Shimura.LevelHecke

namespace Langlands.Shimura.CentralSimpleUnitaryData.HarrisHilbertSpectrum

open KottwitzGlobal KottwitzReal Langlands.Analysis.OperatorIdeals
  Langlands.CentralSimple Langlands.Global Langlands.Global.AdelicGroupPoints
  Langlands.GroupScheme Langlands.TraceFormula LevelHecke

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A] [Module.Finite ℚ A]
  {n : ℕ} {D : CentralSimpleUnitaryData E F A n}
  {Φ : (E →+* ℝ) → (F →+* ℂ)} {C : HarrisSignatureCharts D.toSecondKindInvolution n Φ}
  {hG : IsConnectedReductive D.rationalGroupScheme} (S : D.HarrisHilbertSpectrum C hG)

local notation "s" => D.rationalInvolution
local notation "G" => D.rationalGroupScheme
local notation "Ga" => AdelicGroupPoints ℚ G
local notation "Gf" => (s).FiniteAdelicPoints
local notation "G₁" => normOne s
local notation "Q" => QuotientPoints s

local instance isolationFiniteMeasurableSpace : MeasurableSpace Gf := borel _
local instance isolationFiniteBorelSpace : BorelSpace Gf := ⟨rfl⟩

variable {L : Type} [Field L] [Algebra ℚ L] [Algebra L ℂ]
  {W : Type*} [AddCommGroup W] [Module L W]
  (ρ : (D.rationalInvolution.baseChange L).AlgebraicRepresentation W)
  {χ : Subgroup.center (D.rationalInvolution.Points ℝ) →* ℂˣ}
  {K : CompactOpenLevel D.rationalInvolution.FiniteAdelicPoints}
  (column : ∀ i : S.levelCharacterIndices χ K, S.LevelColumn χ K i.val)
  {U : Type} [AddCommGroup U] [Module ℂ U]
  (π : Representation ℂ D.rationalInvolution.FiniteAdelicPoints U)

/-- The dual-character columns whose scale-twisted finite factor is equivalent to `π`. -/
def finiteTypeIndices : Set (S.dualLevelIndices ρ column) :=
  {i | Nonempty (π.Equiv (S.finiteAction χ i.val.val))}

/-- Equal stable orbital integrals imply equal sums of column traces over the
specified finite type at nonzero level. -/
theorem exists_traces_sum_eq_finiteTypeIndices
    [SecondCountableTopology Gf] [Fintype (S.dualLevelIndices ρ column)]
    [Fintype (S.finiteTypeIndices ρ column π)]
    (hcovol : UnitarySimilitudeInnerTwistCovolumeStatement)
    (horders : SimilitudeCongruenceVolumeOrderIndependenceStatement)
    (hrep : NumberFieldUnitaryConjugateRepresentativesStatement.{0})
    (hD : D.IsDivision) (hr : 3 ≤ n ∨ ∃ i, i ≠ C.distinguished)
    (mr : Measure G₁) [mr.IsHaarMeasure] (mf : Measure Gf) [mf.IsHaarMeasure]
    [mf.IsMulRightInvariant] (hmf : mf (K.subgroup : Set Gf) = 1)
    {c : ℝ≥0} (hc : c ≠ 0)
    (hm : (Measure.map (fun x : G₁ × Gf => (x : Q)) (mr.prod mf) : Measure Q) =
      c • D.normOneQuotientPointsHaar hD hG)
    (hπ : IsAdmissible π) (hπi : π.IsIrreducible) (hfix : fixedVectors π K.subgroup ≠ ⊥)
    (f₁ f₂ : TestFunction s χ) (hf₁ : IsCentrallyCovariant D f₁) (hf₂ : IsCentrallyCovariant D f₂)
    (hstable : ∀ x : (s).Points ℝ, IsSemisimple D C x → ∀ M : StableClassMeasures D C mr x,
      M.densityScale = 1 →
        stableOrbitalIntegral D C M f₁.toFun = stableOrbitalIntegral D C M f₂.toFun)
    (hvan : ∀ P : RealRepresentation.{0, 0, 0, 0} D C, HasCentralCharacter s P.linearAction χ⁻¹ →
      ¬ HasDualInfinitesimalCharacter D C ρ P → P.HasTrace mr f₁.toFun 0 ∧ P.HasTrace mr f₂.toFun 0) :
    ∃ tr₁ tr₂ : S.dualLevelIndices ρ column → ℂ,
      (∀ i, (column i.val).real.HasTrace mr f₁.toFun (tr₁ i) ∧
        (column i.val).real.HasTrace mr f₂.toFun (tr₂ i)) ∧
      ∑ i : S.finiteTypeIndices ρ column π, tr₁ i.val =
        ∑ i : S.finiteTypeIndices ρ column π, tr₂ i.val := by
  classical
  obtain ⟨tr₁, ht₁, hs₁⟩ := S.trace_eq_sum_dualLevelIndices ρ column hD mr mf hmf hm
    f₁ hf₁ (fun P hP hn => (hvan P hP hn).1)
  obtain ⟨tr₂, ht₂, hs₂⟩ := S.trace_eq_sum_dualLevelIndices ρ column hD mr mf hmf hm
    f₂ hf₂ (fun P hP hn => (hvan P hP hn).2)
  have hξ : finiteScaleTwistCharacter s χ⁻¹ = (finiteScaleTwistCharacter s χ)⁻¹ := by
    apply MonoidHom.ext
    intro g
    simp only [finiteScaleTwistCharacter_apply, MonoidHom.inv_apply, inv_inv]
  have hadm (i : S.Index) : IsAdmissible (S.finiteAction χ i) := by
    rw [finiteAction, ← hξ, isAdmissible_finiteScaleTwist_iff]
    exact (S.tensor i).finiteAdmissible
  have hirr (i : S.Index) : (S.finiteAction χ i).IsIrreducible :=
    (isIrreducible_twist_iff _ _).mpr (S.tensor i).finiteIrreducible
  obtain ⟨a, ha⟩ := exists_traceIndicator K π hπ hπi hfix
    (fun i : S.dualLevelIndices ρ column => S.finiteAction χ i.val.val)
    (fun i => hadm i.val.val) (fun i => hirr i.val.val) (fun i => i.val.property.2)
  let φ := toSchwartzBruhat K a
  obtain ⟨ψ₁, hψ₁, havg₁⟩ := D.exists_adelicTestFunction_canonicalNormOneAverage hD hG f₁ φ
  obtain ⟨ψ₂, hψ₂, havg₂⟩ := D.exists_adelicTestFunction_canonicalNormOneAverage hD hG f₂ φ
  have hψ₁I : Integrable ψ₁ (Measure.haar : Measure Ga) :=
    hψ₁.1.1.integrable_of_hasCompactSupport hψ₁.2.1
  have hψ₂I : Integrable ψ₂ (Measure.haar : Measure Ga) :=
    hψ₂.1.1.integrable_of_hasCompactSupport hψ₂.2.1
  have he := D.canonicalIntegratedAction_trace_eq_of_stableOrbitalIntegrals C
    hcovol horders hrep hD hr hG mr mf hc hm f₁ f₂ φ hstable ψ₁ ψ₂ hψ₁ hψ₂ hψ₁I hψ₂I havg₁ havg₂
  have hsum := (hs₁ a ψ₁ hψ₁I hψ₁ havg₁).symm.trans
    ((congrArg (fun z : ℂ => (c : ℂ) * z) he).trans (hs₂ a ψ₂ hψ₂I hψ₂ havg₂))
  have hrestrict (t : S.dualLevelIndices ρ column → ℂ) :
      ∑ i : S.dualLevelIndices ρ column,
        LinearMap.trace ℂ (S.level χ K i.val.val) (Algebra.lsmul ℂ ℂ _ a) * t i =
      ∑ i : S.finiteTypeIndices ρ column π, t i.val := by
    have hfilter : (S.finiteTypeIndices ρ column π).toFinset =
        Finset.univ.filter (fun j => Nonempty (π.Equiv (S.finiteAction χ j.val.val))) := by
      ext j
      simp only [Set.mem_toFinset, Finset.mem_filter, Finset.mem_univ, true_and]
      rfl
    rw [Finset.sum_set_coe (f := t) (S.finiteTypeIndices ρ column π), hfilter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : Nonempty (π.Equiv (S.finiteAction χ i.val.val))
    · rw [(ha i).1 hi, ite_eq_left hi, one_mul]
    · rw [(ha i).2 hi, ite_eq_right hi, zero_mul]
  exact ⟨tr₁, tr₂, fun i => ⟨ht₁ i, ht₂ i⟩,
    (hrestrict tr₁).symm.trans (hsum.trans (hrestrict tr₂))⟩

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisHilbertSpectrum
