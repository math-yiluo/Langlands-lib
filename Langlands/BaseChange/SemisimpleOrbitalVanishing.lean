import Langlands.Algebra.MatrixSplitDefect
import Langlands.Analysis.Local.QuotientCompatibleScaling
import Langlands.BaseChange.ConcordantScalarTranslate
import Langlands.BaseChange.SemisimpleNonNormNeighborhood
import Langlands.HarmonicAnalysis.Distribution.ClopenCutoff
import Langlands.HarmonicAnalysis.UnitConjugation.CompatibleOrbitalMeasures
import Langlands.HarmonicAnalysis.UnitConjugation.RegularMatrixProduct
import Langlands.HarmonicAnalysis.UnitConjugation.RegularOrbitalDensityProof
import Langlands.HarmonicAnalysis.UnitConjugation.SemisimpleOrbitalConvergence

/-! # Semisimple orbital vanishing from regular vanishing -/

noncomputable section

namespace Langlands.BaseChange

open Function Matrix MeasureTheory Set _root_.Topology _root_.Polynomial
open HarmonicAnalysis HarmonicAnalysis.UnitConjugation JacquetLanglands QuotientIntegration
  TraceFormula
open scoped TensorProduct

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

universe u v

private abbrev Mat (F : Type u) (n : ℕ) := Matrix (Fin n) (Fin n) F

private theorem charpoly_separable_of_mem_regularSet {F : Type u} [Field F] {n : ℕ}
    {x : Mat F n} (hx : x ∈ regularSet F (Mat F n)) : x.charpoly.Separable := by
  classical
  let E := AlgebraicClosure F
  let xE := (1 : E) ⊗ₜ[F] x
  let e : E ⊗[F] Mat F n ≃ₐ[E] Mat E n := CentralSimple.matrixBaseChangeChart
  let e' := e.trans (AlgEquiv.funUnique E Unit (Mat E n)).symm
  obtain ⟨a, φ, ha, hφ⟩ :=
    (regularMatrixProduct E (E ⊗[F] Mat F n) Unit (fun _ => n) e').2 xE
      ((regularScalarExtension F E (Mat F n)).2 x |>.mpr hx)
  let ψ := e.symm.trans (φ.trans (AlgEquiv.funUnique E Unit (Mat E n)))
  have he : e xE = x.map (algebraMap F E) := by
    simp [e, xE, CentralSimple.matrixBaseChangeChart_tmul]
  have hψ : ψ (x.map (algebraMap F E)) = diagonal (a ()) := by
    rw [← he]
    change (AlgEquiv.funUnique E Unit (Mat E n)) (φ (e.symm (e xE))) = _
    rw [AlgEquiv.symm_apply_apply, hφ]
    rfl
  let P := x.charpoly
  have hq : aeval (diagonal (a ())) (P.map (algebraMap F E)) = 0 := by
    rw [← hψ]
    refine (aeval_algHom_apply (R := E) ψ.toAlgHom _ _).trans ?_
    change ψ (aeval (x.map (algebraMap F E)) (x.charpoly.map (algebraMap F E))) = 0
    rw [← Matrix.charpoly_map, Matrix.aeval_self_charpoly, map_zero]
  have hroot (i : Fin n) : a () i ∈ P.rootSet E := by
    apply (Matrix.charpoly_monic x).mem_rootSet.mpr
    rw [aeval_eq_aeval_map (T := E) (φ := algebraMap F E) (RingHom.id_comp _)]
    have h := aeval_algHom_apply (diagonalAlgHom (n := Fin n) E) (a ())
      (P.map (algebraMap F E))
    rw [diagonalAlgHom_apply, hq] at h
    have hentry := congrArg (fun m : Mat E n => m i i) h
    simpa [diagonalAlgHom_apply, aeval_pi_apply] using hentry.symm
  let j (i : Fin n) : P.rootSet E := ⟨a () i, hroot i⟩
  have hl := Fintype.card_le_of_injective j (fun _ _ h => ha () (congrArg Subtype.val h))
  rw [Fintype.card_fin] at hl
  refine (card_rootSet_eq_natDegree_iff_of_splits (Matrix.charpoly_monic x).ne_zero
    (IsAlgClosed.splits (P.map (algebraMap F E)))).mp (le_antisymm ?_ ?_)
  · rw [Set.fintypeCard_eq_ncard]
    exact ncard_rootSet_le P E
  · simpa only [P, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] using hl

section Units

variable {A : Type v} [Ring A]

/-- The unit stabilizer of an algebra element agrees with the ordinary centralizer of
the corresponding unit. -/
theorem twistedCentralizer_id_eq_conjugationCentralizer (s : Aˣ) :
    twistedCentralizer (MonoidHom.id Aˣ) s = conjugationCentralizer s.val := by
  ext g
  rw [twistedCentralizer_id, Subgroup.mem_centralizer_singleton_iff,
    mem_conjugationCentralizer_iff]
  exact ⟨fun h => congrArg Units.val h, fun h => Units.ext h⟩

variable [TopologicalSpace A]

private theorem integral_of_orbitalIntegrand_map_to_twisted (s : Aˣ)
    (ν : Measure (LeftQuotient (conjugationCentralizer s.val)))
    {f : A → ℂ} {g : Aˣ → ℂ}
    (h : ∀ u : Aˣ, f ((u⁻¹ * s * u : Aˣ) : A) = g (u⁻¹ * s * u)) :
    twistedOrbitalIntegral (MonoidHom.id Aˣ) s
      (Measure.map (leftQuotientEquivOfEq
        (twistedCentralizer_id_eq_conjugationCentralizer s).symm) ν) g =
      ∫ q, orbitalIntegrand s.val f q ∂ν := by
  unfold twistedOrbitalIntegral
  let e := (leftQuotientEquivOfEq
    (twistedCentralizer_id_eq_conjugationCentralizer s).symm).toMeasurableEquiv
  change (∫ q, twistedOrbitFunction (MonoidHom.id Aˣ) s g q ∂Measure.map e ν) = _
  rw [integral_map_equiv]
  congr 1
  funext q
  induction q using Quotient.inductionOn with
  | h u => exact (h u).symm

private theorem integral_of_orbitalIntegrand_map_from_twisted (s : Aˣ)
    (ν : Measure (LeftQuotient (twistedCentralizer (MonoidHom.id Aˣ) s)))
    {f : A → ℂ} {g : Aˣ → ℂ}
    (h : ∀ u : Aˣ, f ((u⁻¹ * s * u : Aˣ) : A) = g (u⁻¹ * s * u)) :
    (∫ q, orbitalIntegrand s.val f q ∂Measure.map
        (leftQuotientEquivOfEq (twistedCentralizer_id_eq_conjugationCentralizer s)) ν) =
      twistedOrbitalIntegral (MonoidHom.id Aˣ) s ν g := by
  let e := (leftQuotientEquivOfEq
    (twistedCentralizer_id_eq_conjugationCentralizer s)).toMeasurableEquiv
  change (∫ q, orbitalIntegrand s.val f q ∂Measure.map e ν) = _
  unfold twistedOrbitalIntegral
  rw [integral_map_equiv]
  congr 1
  funext q
  induction q using Quotient.inductionOn with
  | h u => exact h u

end Units

section LocalField

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {A : Type v} [Ring A] [Algebra F A] [FiniteDimensional F A] [IsSemisimpleRing A]
  [TopologicalSpace A] [IsModuleTopology F A] [IsTopologicalRing A]
  [MeasurableSpace Aˣ] [BorelSpace Aˣ]

include F in
/-- A Haar measure on the ordinary centralizer in the unit group is right invariant. -/
theorem ordinaryCentralizer_isMulRightInvariant (s : Aˣ)
    (μ : Measure (twistedCentralizer (MonoidHom.id Aˣ) s)) [μ.IsHaarMeasure] [μ.Regular] :
    μ.IsMulRightInvariant := by
  have : T2Space F := LocalFieldTopology.t2Space F
  have : T2Space A := t2Space_of_finiteDimensional F A
  have : LocallyCompactSpace A := locallyCompactSpace_of_finiteDimensional F A
  have : LocallyCompactSpace Aˣ := (finiteAlgebra_isOpenEmbedding_unitsVal (F := F)
    (A := A)).locallyCompactSpace
  have hC := isClosed_conjugationCentralizer s.val
  let : LocallyCompactSpace (conjugationCentralizer s.val) := hC.locallyCompactSpace
  let e := subgroupContinuousMulEquivOfEq (twistedCentralizer_id_eq_conjugationCentralizer s)
  let m := Measure.map e μ
  have : m.IsHaarMeasure := e.isHaarMeasure_map μ
  have : m.Regular := Measure.Regular.map e.toHomeomorph
  have : m.IsMulRightInvariant := conjugationCentralizerUnimodularity F s.val m
  have hmap : Measure.map e.symm m = μ := by
    change Measure.map (e.symm : _ → _) (Measure.map (e : _ → _) μ) = μ
    rw [Measure.map_map (map_continuous e.symm).measurable (map_continuous e).measurable]
    rw [show e.symm ∘ e = id from funext e.symm_apply_apply, Measure.map_id]
  rw [← hmap]
  exact isMulRightInvariant_map e.symm m

private def extendFromUnits [T2Space A] (f : SchwartzBruhat Aˣ) : SchwartzBruhat A :=
  let j := finiteAlgebra_isOpenEmbedding_unitsVal (F := F) (A := A)
  SchwartzBruhat.extendZero j.isOpen_range (Hecke.TestFunction.pullback j.isEmbedding.toHomeomorph.symm f)

omit [CharZero F] [IsSemisimpleRing A] [IsTopologicalRing A] [MeasurableSpace Aˣ] [BorelSpace Aˣ] in
private theorem extendFromUnits_apply [T2Space A] (f : SchwartzBruhat Aˣ) (z : Aˣ) :
    extendFromUnits F f z.val = f z := by
  let j := finiteAlgebra_isOpenEmbedding_unitsVal (F := F) (A := A)
  let e := j.isEmbedding.toHomeomorph
  change SchwartzBruhat.extendZero j.isOpen_range (Hecke.TestFunction.pullback e.symm f)
    (e z).val = f z
  rw [SchwartzBruhat.extendZero_apply_subtype, Hecke.TestFunction.pullback_apply, e.symm_apply_apply]

omit [CharZero F] [IsSemisimpleRing A] [IsTopologicalRing A] [MeasurableSpace Aˣ] [BorelSpace Aˣ] in
private theorem extendFromUnits_apply_of_not_isUnit [T2Space A] (f : SchwartzBruhat Aˣ) {z : A}
    (hz : ¬ IsUnit z) : extendFromUnits F f z = 0 :=
  SchwartzBruhat.extendZero_apply_of_not_mem _ _ hz

/-- Regular vanishing on an invariant clopen neighbourhood implies vanishing at a
semisimple unit in that neighbourhood. -/
theorem semisimpleOrbitalIntegral_eq_zero_of_regular_on_clopen
    (s : Aˣ) (hs : (Algebra.lmul F A s.val).IsSemisimple)
    (f : SchwartzBruhat Aˣ) {V : Set A} (hV : IsClopen V) (hsV : s.val ∈ V)
    (hVconj : ∀ g : Aˣ, ∀ x ∈ V, conjugationHomeomorph g x ∈ V)
    (hvanish : ∀ x : Aˣ, x.val ∈ V → x.val ∈ regularSet F A →
      ∀ (μG : Measure Aˣ) [μG.IsHaarMeasure]
        (μH : Measure (twistedCentralizer (MonoidHom.id Aˣ) x)) [μH.IsHaarMeasure]
        [μH.IsMulRightInvariant] (ν : Measure (LeftQuotient (twistedCentralizer (MonoidHom.id Aˣ) x))),
        IsCompatible _ μG μH ν → twistedOrbitalIntegral (MonoidHom.id Aˣ) x ν f = 0)
    (μG : Measure Aˣ) [μG.IsHaarMeasure]
    (μH : Measure (twistedCentralizer (MonoidHom.id Aˣ) s)) [μH.IsMulRightInvariant]
    (ν : Measure (LeftQuotient (twistedCentralizer (MonoidHom.id Aˣ) s)))
    (hν : IsCompatible _ μG μH ν) :
    twistedOrbitalIntegral (MonoidHom.id Aˣ) s ν f = 0 := by
  let : T2Space F := LocalFieldTopology.t2Space F
  let : T2Space A := t2Space_of_finiteDimensional F A
  let fA := extendFromUnits F f
  let ψ := Whittaker.BruhatCompatibleSupport.clopenCutoff hV fA
  have hψ (x : Aˣ) (hx : x.val ∈ V) : ψ x.val = f x :=
    (Whittaker.BruhatCompatibleSupport.clopenCutoff_apply_of_mem hV fA hx).trans
      (extendFromUnits_apply F f x)
  have hψOrbit (x : Aˣ) (hx : x.val ∈ V) (g : Aˣ) :
      ψ ((g⁻¹ * x * g : Aˣ) : A) = f (g⁻¹ * x * g) :=
    hψ _ (hVconj g⁻¹ _ hx)
  let hC := twistedCentralizer_id_eq_conjugationCentralizer s
  let : (Measure.map (subgroupContinuousMulEquivOfEq hC) μH).IsMulRightInvariant :=
    isMulRightInvariant_map _ _
  let νA := Measure.map (leftQuotientEquivOfEq hC) ν
  have hνA := isCompatible_of_eq hC μG μH ν hν
  have : νA.Regular := hνA.regular
  have hclosed : IsClosed (conjugationSaturation ({s.val} : Set A)) := by
    let p := minpoly F (Algebra.lmul F A s.val)
    have hp : p.Separable := PerfectField.separable_iff_squarefree.mpr hs.minpoly_squarefree
    apply isClosed_conjugationSaturation_of_separable F hp
    apply Algebra.lmul_injective (R := F)
    rw [← aeval_algHom_apply, map_zero]
    exact minpoly.aeval F _
  let hconv := orbitalIntegralConverges_of_isClosed_orbit F s.val hclosed νA
  have hzero := lieAlgebraRegularOrbitalDensity F A ψ (by
    intro x hx mQ hQ mG _ mH _ _ η hη hηconv
    have hms : mQ = leftQuotientMeasurableSpace (conjugationCentralizer x) :=
      hQ.measurable_eq.trans (leftQuotient_borelSpace (conjugationCentralizer x)).measurable_eq.symm
    subst mQ
    rw [orbitalDistribution_apply]
    by_cases h : x ∈ V ∧ IsUnit x
    · obtain ⟨hxV, ⟨t, rfl⟩⟩ := h
      let hc := (twistedCentralizer_id_eq_conjugationCentralizer t).symm
      let mt := Measure.map (subgroupContinuousMulEquivOfEq hc) mH
      let ηt := Measure.map (leftQuotientEquivOfEq hc) η
      have : mt.IsHaarMeasure := (subgroupContinuousMulEquivOfEq hc).isHaarMeasure_map mH
      have : mt.IsMulRightInvariant := isMulRightInvariant_map _ _
      have ht := hvanish t hxV hx mG mt ηt (isCompatible_of_eq hc mG mH η hη)
      rw [← ht]
      exact (integral_of_orbitalIntegrand_map_to_twisted t η (hψOrbit t hxV)).symm
    · have hzero : orbitalIntegrand x ψ = 0 := by
        funext q
        induction q using Quotient.inductionOn with
        | h g =>
          change ψ (conjugationHomeomorph g⁻¹ x) = 0
          by_cases hg : conjugationHomeomorph g⁻¹ x ∈ V
          · rw [Whittaker.BruhatCompatibleSupport.clopenCutoff_apply_of_mem hV fA hg]
            apply extendFromUnits_apply_of_not_isUnit
            intro hu
            apply h
            have hxV := hVconj g _ hg
            rw [← conjugationHomeomorph_mul, mul_inv_cancel, conjugationHomeomorph_one] at hxV
            refine ⟨hxV, ?_⟩
            have hxu := (g.isUnit.mul hu).mul g⁻¹.isUnit
            simpa [conjugationHomeomorph_apply, ← mul_assoc] using hxu
          · exact Whittaker.BruhatCompatibleSupport.clopenCutoff_apply_of_notMem hV fA hg
      rw [hzero]
      exact integral_zero _ _)
    (orbitalDistribution s.val νA hconv)
    (orbitalDistribution_isConjugationInvariant s.val νA hνA.right_invariant hconv)
  rw [orbitalDistribution_apply] at hzero
  rw [← hzero]
  exact (integral_of_orbitalIntegrand_map_from_twisted s ν (hψOrbit s hsV)).symm

end LocalField

/-- Vanishing of a test function's regular orbital integrals at non-norms implies the
same vanishing at every semisimple non-norm of the general linear group. -/
theorem generalLinear_semisimpleOrbitalIntegral_eq_zero_of_regular_nonNorm
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {E : Type v} [CommRing E] [Algebra F E]
    {σ : E ≃ₐ[F] E} {l n : ℕ} [NeZero n] (hσ : IsCyclicAlgebra σ l)
    [MeasurableSpace (GeneralLinear n F)] [BorelSpace (GeneralLinear n F)]
    (s : GeneralLinear n F) (hs : (Algebra.lmul F (Mat F n) s.val).IsSemisimple)
    (hn : ¬ IsNorm σ l s) (f : SchwartzBruhat (GeneralLinear n F))
    (μ : Measure (GeneralLinear n F)) [μ.IsHaarMeasure] [μ.IsMulRightInvariant] [μ.Regular]
    (hvanish : ∀ x : GeneralLinear n F, IsRegularSemisimple x → (¬ IsNorm σ l x) →
      ∀ (m : Measure (twistedCentralizer (MonoidHom.id _) x)) [m.IsHaarMeasure]
        [m.IsMulRightInvariant] (η : Measure (LeftQuotient (twistedCentralizer (MonoidHom.id _) x))),
        IsCompatible _ μ m η → twistedOrbitalIntegral (MonoidHom.id _) x η f = 0)
    (m : Measure (twistedCentralizer (MonoidHom.id _) s)) [m.IsMulRightInvariant]
    (ν : Measure (LeftQuotient (twistedCentralizer (MonoidHom.id _) s)))
    (hν : IsCompatible _ μ m ν) :
    twistedOrbitalIntegral (MonoidHom.id _) s ν f = 0 := by
  let : T2Space F := LocalFieldTopology.t2Space F
  let : IsModuleTopology F (Mat F n) := inferInstanceAs (IsModuleTopology F (Fin n → Fin n → F))
  let : IsTopologicalRing (Mat F n) := IsModuleTopology.isTopologicalRing F _
  let : T2Space (Mat F n) := t2Space_of_finiteDimensional F _
  let : LocallyCompactSpace (Mat F n) := locallyCompactSpace_of_finiteDimensional F _
  let : SecondCountableTopology (Mat F n) := secondCountableTopology_of_finiteDimensional F _
  let j := finiteAlgebra_isOpenEmbedding_unitsVal (F := F) (A := Mat F n)
  let : LocallyCompactSpace (GeneralLinear n F) := j.locallyCompactSpace
  let : SecondCountableTopology (GeneralLinear n F) := j.isEmbedding.secondCountableTopology
  let : NontriviallyNormedField F := LocalGalois.localNormedField F
  let : CompleteSpace F := LocalGalois.localNormedField_complete F
  let : IsUltrametricDist F := LocalGalois.localNormedField_ultrametric F
  obtain ⟨V, hV, hsV, hVconj, hVnorm⟩ := exists_clopen_neighborhood_regular_nonNorm hσ s hs hn
  refine semisimpleOrbitalIntegral_eq_zero_of_regular_on_clopen F s hs f hV hsV hVconj
    (fun x hxV hxr mG _ mH _ _ η hη => ?_) μ m ν hν
  have hr : IsRegularSemisimple x := charpoly_separable_of_mem_regularSet hxr
  let H := twistedCentralizer (MonoidHom.id _) x
  have hH : IsClosed (H : Set (GeneralLinear n F)) := by
    rw [show H = conjugationCentralizer x.val from twistedCentralizer_id_eq_conjugationCentralizer x]
    exact isClosed_conjugationCentralizer x.val
  let : LocallyCompactSpace H := hH.locallyCompactSpace
  let : SecondCountableTopology H := IsEmbedding.subtypeVal.secondCountableTopology
  have : mH.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
  obtain ⟨η₀, hη₀⟩ := compatibleMeasureExists H hH μ mH
  have heq := hη₀.smul_eq_smul hH hη (Measure.isMulLeftInvariant_eq_smul mG μ) (b := 1)
    (one_smul _ _).symm
  rw [one_smul] at heq
  unfold twistedOrbitalIntegral
  rw [heq, integral_smul_nnreal_measure]
  exact smul_eq_zero_of_right _ (hvanish x hr (hVnorm x hxV hr) mH η₀ hη₀)

end Langlands.BaseChange
