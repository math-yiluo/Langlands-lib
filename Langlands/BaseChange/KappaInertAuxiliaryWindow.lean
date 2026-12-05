import Langlands.BaseChange.CyclicAlgebraBaseChange
import Langlands.BaseChange.CyclicKappaGlobalCharacter
import Langlands.BaseChange.EllipticCharacterOrthogonalityReduction
import Langlands.BaseChange.KappaTrivialCentralizerRestrictionStatement
import Langlands.BaseChange.KappaUnramifiedCuspidalTestStatement
import Langlands.Global.AdelicFunctoriality.IdeleNormOpen
import Langlands.Global.Arithmetic.CyclicFiniteLocalNormKernel
import Langlands.TraceFormula.CyclicFinitePlaceSelection

/-!
# Open sets for the inert auxiliary places

See `KappaInertAuxiliaryWindow.md`.
-/

noncomputable section

open NumberField IsDedekindDomain MeasureTheory
open scoped TensorProduct NumberField.LiesOver NNReal
open scoped Langlands.Global.AdelicFunctoriality.FiniteExtension

namespace Langlands.BaseChange

open Global Global.AdelicFunctoriality HarmonicAnalysis JacquetLanglands QuotientIntegration
open TraceFormula

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

/-- Conjugation by a fixed element as an isomorphism of topological groups. -/
def conjugationContinuousMulEquiv {G : Type*} [Group G] [TopologicalSpace G]
    [ContinuousMul G] (g : G) : G ≃ₜ* G where
  __ := MulAut.conj g
  continuous_toFun := (continuous_const.mul continuous_id).mul continuous_const
  continuous_invFun := (continuous_const.mul continuous_id).mul continuous_const

theorem determinant_conjugationContinuousMulEquiv {F : Type*} [Field F] [TopologicalSpace F]
    [IsTopologicalRing F] {n : ℕ} (g x : GeneralLinear n F) :
    GeneralLinear.determinant (conjugationContinuousMulEquiv g x) = GeneralLinear.determinant x := by
  change GeneralLinear.determinant (g * x * g⁻¹) = _
  rw [map_mul, map_mul, map_inv, mul_comm (GeneralLinear.determinant g), mul_assoc,
    mul_inv_cancel, mul_one]

section Places

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [FiniteDimensional K L]

omit [NumberField K] [FiniteDimensional K L] in
private theorem subsingleton_finitePlacesAbove_of_prime (v : Global.FinitePlace K)
    (hv : (Ideal.map (algebraMap (𝓞 K) (𝓞 L)) v.asIdeal).IsPrime) :
    Subsingleton (FinitePlacesAbove L v) := by
  have hmax := hv.isMaximal (Ideal.map_ne_bot_of_ne_bot v.ne_bot)
  have heq (w : FinitePlacesAbove L v) :
      Ideal.map (algebraMap (𝓞 K) (𝓞 L)) v.asIdeal = w.1.asIdeal := by
    let := w.2
    apply hmax.eq_of_le w.1.isPrime.ne_top
    apply Ideal.map_le_iff_le_comap.mpr
    exact (Ideal.over_def (A := 𝓞 K) w.1.asIdeal v.asIdeal).le
  refine ⟨fun w w' => Subtype.ext ?_⟩
  exact HeightOneSpectrum.ext (heq w |>.symm.trans (heq w'))

private local instance completionValuativeRel {K : Type} [Field K] [NumberField K]
    (v : Global.FinitePlace K) : ValuativeRel (v.adicCompletion K) :=
  (CompletionPadic.topologicalData v).valuativeRel

private local instance completionLocalField {K : Type} [Field K] [NumberField K]
    (v : Global.FinitePlace K) : IsNonarchimedeanLocalField (v.adicCompletion K) :=
  (CompletionPadic.topologicalData v).localField

private theorem mem_completionIntegers_units_of_absValue_eq_one
    (v : Global.FinitePlace K) (x : (v.adicCompletion K)ˣ)
    (hx : LocalField.residueNormalizedAbsoluteValue (v.adicCompletion K) ↑x = 1) :
    x ∈ (v.adicCompletionIntegers K).units := by
  let F := v.adicCompletion K
  have hv : (1 : ℝ≥0) < (LocalField.residueCardinality F : ℝ≥0) := by
    exact_mod_cast LocalField.residueCardinality_gt_one F
  have hnorm : FML.normalizedMultiplicativeValuation F ↑x = 1 := by
    apply (WithZeroMulInt.toNNReal_strictMono hv).injective
    apply NNReal.coe_injective
    rw [map_one]
    exact hx
  let e := IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt F
  have hval : ValuativeRel.valuation F ↑x = 1 := by
    apply e.injective
    rw [map_one]
    exact hnorm
  have hcmp (a b : F) : ValuativeRel.valuation F a ≤ ValuativeRel.valuation F b ↔
      Valued.v a ≤ Valued.v b :=
    ((ValuativeRel.valuation F).vle_iff_le).symm.trans (CompletionPadic.topologicalData_vle v a b)
  apply (valued_eq_one_iff_mem_units v x).mp
  apply le_antisymm
  · simpa only [map_one] using (hcmp ↑x 1).mp (by rw [hval, map_one])
  · simpa only [map_one] using (hcmp 1 ↑x).mp (by rw [hval, map_one])

omit [FiniteDimensional K L] in
private theorem cyclicAtUniqueFinitePlace [IsGalois K L] [Algebra.FormallyUnramified K L]
    {s : L ≃ₐ[K] L} {d : ℕ} (hs : IsCyclicAlgebra s d) (v : Global.FinitePlace K)
    (w : FinitePlacesAbove L v) (hw : ∀ w' : FinitePlacesAbove L v, w' = w) :
    IsCyclicAlgebra ((tensorUniqueCompletion v w hw).autCongr
      (tensorFactorAut (v.adicCompletion K) s)) d := by
  let F := v.adicCompletion K
  let e := tensorUniqueCompletion v w hw
  let τ := tensorFactorAut F s
  have h := hs.scalarExtension F
  refine ⟨inferInstance, e.toLinearEquiv.finrank_eq.symm.trans h.2.1, inferInstance,
    (orderOf_injective e.autCongr.toMonoidHom e.autCongr.injective τ).trans h.2.2.2.1, ?_⟩
  intro x hx
  have hx' : e (τ (e.symm x)) = x := hx
  obtain ⟨a, ha⟩ := h.2.2.2.2 (e.symm x) (e.injective (hx'.trans (e.apply_symm_apply x).symm))
  exact ⟨a, by rw [← e.commutes, ha, e.apply_symm_apply]⟩

local notation "M[" K "," v "," n "]" => GeneralLinear n (HeightOneSpectrum.adicCompletion K v)

/-- Over a finite place whose extended ideal is prime, pull an open cuspidal test locus
back from the downstairs general linear group to the completed tensor. -/
theorem exists_kappaInertAuxiliaryWindow
    (hTest : KappaUnramifiedCuspidalTestStatement.{0})
    (hRestr : KappaTrivialCentralizerRestrictionStatement.{0, 0})
    [IsGalois K L] [IsCyclic (L ≃ₐ[K] L)] {s : L ≃ₐ[K] L} {d m : ℕ}
    (hs : IsCyclicAlgebra s d) (hm : 0 < m) (b : Module.Basis (Fin d) K L)
    {ξ : HeckeCharacter K} (hξ : ξ.HasNormKernel L)
    (χ : IdeleClasses K →ₜ* Circle) (hχ : ∀ a, Circle.toUnits (χ a) = ξ a)
    (v : Global.FinitePlace K) (hv : ξ.IsUnramifiedAt v)
    (hprime : (Ideal.map (algebraMap (𝓞 K) (𝓞 L)) v.asIdeal).IsPrime) :
    letI : MeasurableSpace (M[K, v, m * d]) := borel _
    haveI : BorelSpace (M[K, v, m * d]) := ⟨rfl⟩
    let κ := (χ.comp (finiteClassInclusion K v)).toMonoidHom
    ∃ (W : Set (GeneralLinear m (LocalBaseChangeAlgebra K L (.inr v))))
      (g : M[K, v, m * d]) (f : SchwartzBruhat (M[K, v, m * d])),
      IsOpen W ∧ W.Nonempty ∧ HasVanishingConstantTerms (f : M[K, v, m * d] → ℂ) ∧
      ∀ t ∈ W,
        let r := restrictionOver (b.baseChange (v.adicCompletion K)) m t
        let γ := conjugationContinuousMulEquiv g r
        IsRegularElliptic r ∧ IsRegularElliptic γ ∧
        ∀ (μ : Measure (M[K, v, m * d])) [μ.IsHaarMeasure]
          (μγ : Measure (glCentralizer γ)) [μγ.IsHaarMeasure] [μγ.IsMulRightInvariant]
          (ν : Measure (LeftQuotient (glCentralizer γ))),
          IsCompatible (glCentralizer γ) μ μγ ν → kappaOrbitalIntegral κ γ ν f ≠ 0 := by
  classical
  let F := v.adicCompletion K
  let : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  let : NontriviallyNormedField F := Valued.toNontriviallyNormedField F (WithZero (Multiplicative ℤ))
  let : TopologicalSpace (F ⊗[K] L) := moduleTopology F _
  let : IsModuleTopology F (F ⊗[K] L) := ⟨rfl⟩
  let : IsTopologicalRing (F ⊗[K] L) := IsModuleTopology.isTopologicalRing F _
  have : Subsingleton (FinitePlacesAbove L v) := subsingleton_finitePlacesAbove_of_prime v hprime
  let w : FinitePlacesAbove L v := Classical.arbitrary _
  let hw (w' : FinitePlacesAbove L v) : w' = w := Subsingleton.elim _ _
  let := w.2
  let E := w.1.adicCompletion L
  have : IsModuleTopology F E := isModuleTopologyOfFiniteDimensional
  have : Algebra.FormallyUnramified K L := Algebra.FormallyUnramified.of_isSeparable K L
  let e := tensorUniqueCompletion v w hw
  let c := (b.baseChange F).map e.toLinearEquiv
  let κc := χ.comp (finiteClassInclusion K v)
  let κ := κc.toMonoidHom
  have hc (a : Fˣ) : Circle.toUnits (κ a) = ξ.finiteComponent v a := hχ _
  have hk : κ.ker = LocalClassField.normSubgroup F E := by
    ext a
    have hn := SetLike.ext_iff.mp (HeckeCharacter.finiteComponent_ker_eq_localNorm v w.1 hξ) a
    change (κ a = 1) ↔ a ∈ LocalClassField.normSubgroup F E
    rw [← circleToUnits_injective.eq_iff, hc, map_one]
    exact hn
  have hu (a : Fˣ) (ha : LocalField.residueNormalizedAbsoluteValue F ↑a = 1) : κ a = 1 := by
    apply circleToUnits_injective
    rw [hc, map_one]
    exact hv a (mem_completionIntegers_units_of_absValue_eq_one v a ha)
  have hpow : κ ^ (m * d) = 1 := by
    apply MonoidHom.ext
    intro a
    apply circleToUnits_injective
    change Circle.toUnits (κ a ^ (m * d)) = Circle.toUnits 1
    rw [map_pow, hc, map_one, Nat.mul_comm, pow_mul]
    change (ξ (finiteClassInclusion K v a) ^ d) ^ m = 1
    rw [normKernelCharacter_pow_eq_one hξ b (finiteClassInclusion K v a), one_pow]
  obtain ⟨f, hf, U, hU, ⟨γ, hγ⟩, hlocal⟩ :=
    hTest F (m * d) (Nat.mul_pos hm hs.pos) κ κc.continuous hu hpow
  obtain ⟨g, t, ht⟩ :=
    (hRestr F E _ d (cyclicAtUniqueFinitePlace hs v w hw) κ hk).2 m c γ
      (hlocal γ hγ).1.isRegularSemisimple (hlocal γ hγ).2.1
  let r := restrictionOver (b.baseChange F) m
  let a := conjugationContinuousMulEquiv g
  let W := (a ∘ r) ⁻¹' U
  have hrcont : Continuous r := continuous_restrictionOver (m := m) (b.baseChange F)
  refine ⟨W, g, f, hU.preimage (a.continuous.comp hrcont), ?_, hf, ?_⟩
  · let et := generalLinearRingEquiv (n := m) e.toRingEquiv
      (tensorUniqueCompletion_bicontinuous v w hw).1 (tensorUniqueCompletion_bicontinuous v w hw).2
    have hr : r (et.symm t) = restrictionEmbedding c m t := by
      have hb (i : Fin d) : e.toRingHom ((b.baseChange F) i) = c i := rfl
      have hcoord (x : F ⊗[K] L) (i : Fin d) :
          c.repr (e.toRingHom x) i = (RingHom.id F) ((b.baseChange F).repr x i) := by
        change (b.baseChange F).repr (e.symm (e x)) i = _
        rw [e.symm_apply_apply, RingHom.id_apply]
      have h := restrictionOver_map (b.baseChange F) c (RingHom.id F) e.toRingHom
        hb hcoord (et.symm t)
      change restrictionOver c m (et (et.symm t)) = _ at h
      rw [et.apply_symm_apply] at h
      apply Eq.symm
      change restrictionOver c m t = _
      simpa only [Matrix.GeneralLinearGroup.map_id, MonoidHom.id_apply] using h
    refine ⟨et.symm t, ?_⟩
    change g * r (et.symm t) * g⁻¹ ∈ U
    rw [hr, ← ht]
    simpa [mul_assoc] using hγ
  · intro y hy
    have h := hlocal (a (r y)) hy
    exact ⟨(isRegularElliptic_mul_conj_inv_iff g (r y)).mp h.1, h.1, h.2.2⟩

end Places

end Langlands.BaseChange
